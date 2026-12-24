import RegScript.CSourceDeclaredWorkspace
import RegScript.BankMemmove

namespace RegScript.CSource.BatchCursor
open CellWrite (Pointer)
open BankMemmove (Memory)

/-- Workspace order[] has a dedicated block, disjoint from resident
payloads (0), allocated banks (1) and temporary spans (2). -/
def ageOrigin : Pointer := ⟨3,0⟩

/-- Both byte orders implement memcpy to/from the same native uint32_t. -/
inductive Order where
  | little | big

def offset : Order → Nat → Nat
  | .little, i => i
  | .big, i => 3-i

def digit (v : UInt32) (i : Nat) : UInt8 := (v >>> (8*i).toUInt32).toUInt8

def word (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

private theorem word_digits (v : UInt32) : word (digit v 0) (digit v 1) (digit v 2) (digit v 3) = v := by
  change v.toUInt8.toUInt32 ||| ((v >>> 8).toUInt8.toUInt32 <<< 8) |||
    ((v >>> 16).toUInt8.toUInt32 <<< 16) ||| ((v >>> 24).toUInt8.toUInt32 <<< 24) = v
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bound
  let low (x : BitVec 32) := (x.setWidth 8).setWidth 32
  let x := v.toBitVec
  change ((low x ||| (low (x >>> (8 : Nat)) <<< (8 : Nat)) |||
    (low (x >>> (16 : Nat)) <<< (16 : Nat)) ||| (low (x >>> (24 : Nat)) <<< (24 : Nat))).getLsbD i) = x.getLsbD i
  simp only [low,BitVec.getLsbD_or,BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  by_cases a : i < 8 <;> by_cases b : i < 16 <;> by_cases c : i < 24 <;>
    simp (disch := omega) [bound,a,b,c] <;> grind

def get (o : Order) (m : Memory) (p : Pointer) (slot : Nat) : UInt32 :=
  let byte i := m (p.add (4*slot+offset o i))
  word (byte 0) (byte 1) (byte 2) (byte 3)

def put (o : Order) (m : Memory) (p : Pointer) (slot : Nat) (v : UInt32) : Memory :=
  fun q =>
    let start := p.offset+4*slot
    if q.block = p.block ∧ start ≤ q.offset ∧ q.offset < start+4 then
      digit v (offset o (q.offset-start))
    else m q

def reset (m : Memory) (p : Pointer) (count : Nat) : Memory :=
  fun q => if q.block = p.block ∧ p.offset ≤ q.offset ∧ q.offset < p.offset+4*count then 0 else m q

private theorem loaded (o : Order) (m : Memory) (p : Pointer) (slot : Nat) (v : UInt32) (i : Nat) (hi : i < 4) :
    put o m p slot v (p.add (4*slot+offset o i)) = digit v i := by
  cases o <;> simp only [offset,put,Pointer.add,true_and] <;>
    rw [if_pos (by omega)] <;> congr 1 <;> omega

theorem get_put (o : Order) (m : Memory) (p : Pointer) (slot : Nat) (v : UInt32) :
    get o (put o m p slot v) p slot = v := by
  unfold get
  simp only [loaded o m p slot v _ (by decide : 0<4), loaded o m p slot v _ (by decide : 1<4),
    loaded o m p slot v _ (by decide : 2<4), loaded o m p slot v _ (by decide : 3<4)]
  exact word_digits v

theorem get_other (o : Order) (m : Memory) (p : Pointer) (slot other : Nat) (v : UInt32) (hne : slot ≠ other) :
    get o (put o m p slot v) p other = get o m p other := by
  have byte (i : Nat) (hi : i<4) : put o m p slot v (p.add (4*other+offset o i)) = m (p.add (4*other+offset o i)) := by
    cases o <;> simp only [put,Pointer.add,offset,true_and] <;> rw [if_neg (by omega)]
  simp only [get,byte _ (by decide : 0<4),byte _ (by decide : 1<4),
    byte _ (by decide : 2<4),byte _ (by decide : 3<4)]

theorem get_reset (o : Order) (m : Memory) (p : Pointer) (count slot : Nat) (lt : slot < count) :
    get o (reset m p count) p slot = 0 := by
  have byte (i : Nat) (hi : i<4) : reset m p count (p.add (4*slot+offset o i)) = 0 := by
    cases o <;> simp only [reset,Pointer.add,offset,true_and] <;> rw [if_pos (by omega)]
  simp only [get,byte _ (by decide : 0<4),byte _ (by decide : 1<4),
    byte _ (by decide : 2<4),byte _ (by decide : 3<4)]
  rfl

/-- Half-open byte range occupied by the first n native cursors. -/
def inCursors (p : Pointer) (n : Nat) (q : Pointer) : Prop :=
  q.block = p.block ∧ p.offset ≤ q.offset ∧ q.offset < p.offset + 4*n

theorem cursor_byte (o : Order) (p : Pointer) {n slot i : Nat} (live : slot < n) (byte : i < 4) :
    inCursors p n (p.add (4*slot + offset o i)) := by
  cases o <;> simp only [inCursors,Pointer.add,offset,true_and] <;> omega

theorem get_inside (o : Order) (p : Pointer) {n slot : Nat} (live : slot < n)
    {m next : Memory} (same : ∀ q, inCursors p n q → m q = next q) :
    get o m p slot = get o next p slot := by
  have byte (i : Nat) (hi : i < 4) :
      m (p.add (4*slot + offset o i)) = next (p.add (4*slot + offset o i)) :=
    same _ (cursor_byte o p live hi)
  simp only [get,byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

theorem put_outside (o : Order) (m : Memory) (p : Pointer) (n slot : Nat) (v : UInt32)
    (live : slot < n) (q : Pointer) (outside : ¬ inCursors p n q) :
    put o m p slot v q = m q := by
  unfold inCursors at outside
  simp only [put]
  rw [if_neg (by omega)]

theorem reset_outside (m : Memory) (p : Pointer) (n used : Nat) (fits : used ≤ n)
    (q : Pointer) (outside : ¬ inCursors p n q) : reset m p used q = m q := by
  unfold inCursors at outside
  exact if_neg (by omega)

def image (o : Order) (m : Memory) (p : Pointer) (count : Nat) : List Nat :=
  (List.range count).map fun i => (get o m p i).toNat

theorem reset_image (o : Order) (m : Memory) (p : Pointer) (count : Nat) :
    image o (reset m p count) p count = List.replicate count 0 := by
  apply List.ext_getElem
  · simp [image]
  · intro i hi hj
    have lt : i < count := by simpa [image] using hi
    simp [image,get_reset o m p count i lt]

theorem put_image (o : Order) (m : Memory) (p : Pointer) (count slot : Nat) (v : UInt32) :
    image o (put o m p slot v) p count = (image o m p count).set slot v.toNat := by
  apply List.ext_getElem
  · simp [image]
  · intro i hi hj
    by_cases eq : slot = i
    · subst slot; simp [image,get_put]
    · simp [image,eq,get_other o m p slot i v eq]

theorem image_slot (o : Order) (m : Memory) (p : Pointer) (count i : Nat) (hi : i<count) :
    (image o m p count)[i]? = some (get o m p i).toNat := by
  simp [image,hi]

/-- The local block is separate from every register. In the resident
block the first bank immediately follows the named register cells. -/
def separate (p : Pointer) : Prop := p = ⟨0,15*520⟩ ∨ p = ⟨1,0⟩

/-- The bank allocation and the number of workspace ages. Different block identities
distinguish freshly allocated storage from the resident register allocation. -/
structure Storage where
  mem : Memory
  origin : Pointer
  slots : Nat
  separated : separate origin

def Storage.bank (s : Storage) := BankMemmove.arena s.mem s.origin

/-- Replace the bank bytes after an opcode or routine mutates its arena. -/
def Storage.withBank (s : Storage) (a : BankStorage.Arena) : Storage :=
  let start := s.origin.offset
  {s with mem := fun p =>
    if p.block = s.origin.block ∧ start ≤ p.offset then a (p.offset-start) else s.mem p}

theorem withBank_view (s : Storage) (a : BankStorage.Arena) : (s.withBank a).bank = a := by
  funext i
  simp [Storage.withBank,Storage.bank,BankMemmove.arena,Pointer.add]

theorem separate_age {p : Pointer} (h : separate p) : p.block ≠ ageOrigin.block := by
  rcases h with rfl | rfl <;> decide

theorem withBank_get (s : Storage) (a : BankStorage.Arena) (o : Order) (slot : Nat) :
    get o (s.withBank a).mem ageOrigin slot = get o s.mem ageOrigin slot := by
  apply get_inside o ageOrigin (Nat.lt_succ_self slot)
  intro q inside
  have different := (separate_age s.separated).symm
  simp only [Storage.withBank,inside.1,different,false_and,if_false]

def backed (bytes : BankStorage.Arena) (origin : Pointer) (slots : Nat)
    (ok : separate origin) : Storage :=
  ⟨fun p => if p.block = origin.block then bytes p.offset else 0, origin, slots, ok⟩

open DeclaredWorkspace (layout)

/-- Use the imported allocator choice at both exact capacity and
overflow. Only the bank bytes participate in this decision. -/
def reserve (w : DeclaredWorkspace.Workspace) (arrays : Bool) (slots bankBytes : Nat) : Option Storage :=
  let capacity := (w.residentSlots - layout.registers)*w.cellWidth
  if layout.owns arrays (decide (bankBytes > capacity)) then
    (DeclaredWorkspace.allocate w arrays bankBytes).map fun m => backed m ⟨1,0⟩ slots (.inr rfl)
  else some (backed w.resident ⟨0,layout.registers*w.cellWidth⟩ slots (by
    left
    rw [show layout.registers = 15 from DequeControl.dimensions.1,w.width]))

theorem reserve_bank (w : DeclaredWorkspace.Workspace) (arrays : Bool) (slots bankBytes : Nat) :
    (reserve w arrays slots bankBytes).map Storage.bank =
      DeclaredWorkspace.backing w arrays bankBytes := by
  simp only [reserve, DeclaredWorkspace.backing]
  split
  · cases DeclaredWorkspace.allocate w arrays bankBytes with
    | none => rfl
    | some arena =>
      apply congrArg some
      funext i
      simp [Storage.bank,backed,BankMemmove.arena,Pointer.add]
  · rfl

theorem reserve_table {w : DeclaredWorkspace.Workspace} {slots bytes : Nat} {s : Storage}
    {banks : List ReleaseDirectory.Bank}
    (alloc : reserve w (banks.any ReleaseDirectory.Bank.array) slots bytes = some s) :
    (⟨s.bank, banks.map DeclaredBanks.descriptor⟩ : DeclaredBanks.Table) =
      DeclaredBanks.Table.fresh s.bank banks := by
  have projected := reserve_bank w (banks.any ReleaseDirectory.Bank.array) slots bytes
  rw [alloc, Option.map_some] at projected
  exact DeclaredWorkspace.backed_table projected.symm

end RegScript.CSource.BatchCursor
