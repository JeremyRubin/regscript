import RegScript.RVLeaves
import RegScript.RVSlot

/-! Clang inlines the slot choice in destination. A page-aligned
position installs its new owner before returning the address. A later
fragment in the same page uses only the stored current pointer. -/
namespace RegScript.RVDestination
open RV64 Zstd RVSlot

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

private def lookup (m : Alu) (out pos i : Nat) (next : Nat → Trace) : Trace :=
  if m.right pos 17 = 0 then next (m.plus i 0) else
  .read 8 (m.plus out 16) fun tape =>
    let scaled := m.subWord (m.left i 3) (m.left i 1)
    let p := m.plus tape (m.shift (m.plus scaled (2^64 - 384)) 3)
    .read 1 (m.plus p 0) fun lo =>
      let amount := m.mask scaled 6
      let slot := fun word => next (m.mask (m.shift word amount) 63)
      if amount < m.plus 0 3 then slot lo else
      .read 1 (m.plus p 1) fun hi => slot (m.join (m.left hi 8) lo)

private def install (m : Alu) (out page offset slot : Nat) : Trace :=
  .read 8 (m.plus out 0) fun base =>
    let owner := m.plus out (m.left slot 1)
    let current := m.plus base (m.leftWord slot 11)
    .write 2 (m.plus owner 24) (m.half page) <|
    .write 8 (m.plus out 152) current <|
    .ret (m.plus current offset)

private def effects (m : Alu) (out : Nat) : Trace :=
  .read 4 (m.plus out 8) fun pos =>
    let offset := m.mask pos 2047
    let page := m.right pos 11
    if offset = 0 then lookup m out pos page (install m out page offset) else
    .read 8 (m.plus out 152) fun current => .ret (m.plus current offset)

private theorem execute (m : Alu) (regs : Registers) :
    run m (load destinationBytes 0) 32 0 regs = effects m (regs 10) := by rfl

private theorem add_fits {a b : Nat} (h : a + b < 2^64) : add a b = a + b :=
  Nat.mod_eq_of_lt h

private theorem selected {i word : Nat} (hw : word < 65536) :
    (srlw word (shift i) &&& 63) = ((word >>> shift i) &&& 63) := by
  have small : (srlw word (shift i) &&& 63) ≤ 63 := Nat.and_le_right
  have h := machine_result (i := i) hw
  rw [add_fits (by omega)] at h
  exact h

/-- The direct-slot guard tests the position, unlike the standalone
slot routine. The subsequent tape reads and resulting index agree. -/
private theorem lookup_eq (tape : ByteArray) (next : Nat → Trace) {out start pos i v : Nat}
    {rest : List Event} (record : out+160 ≤ 2^64) (backing : start+tape.size ≤ 2^64)
    (index : i = pos/2048) (small : i*2048 < 4000000)
    (room : offset i + width i ≤ tape.size)
    (done : (next (optimized tape i)).matches rest v) :
    (lookup rv out pos i next).matches (RVSlot.events tape out start i ++ rest) v := by
  have first : pos >>> 17 = 0 ↔ i < 64 := by rw [Nat.shiftRight_eq_div_pow]; omega
  simp only [lookup, rv, first, RVSlot.events, access_eq, optimized] at done ⊢
  by_cases direct : i < 64
  · simp only [direct, if_true, List.nil_append, add_fits (by omega : i+0 < 2^64)] at done ⊢
    exact done
  unfold width at room
  rw [if_neg direct] at room
  have fits : start + offset i < 2^64 := by split at room <;> omega
  have lo : byteAt tape (offset i) < 256 := UInt8.toNat_lt _
  simp only [direct, if_false, Trace.matches, Trace.reaches, true_and, List.cons_append,
    show subw (slli i 3) (slli i 1) = x i from rfl, machine_offset direct small,
    machine_shift small, add_fits (by omega : out + 16 < 2^64), add_fits fits,
    add_fits (by omega : start + offset i + 0 < 2^64), Nat.add_zero,
    show add 0 3 = 3 from rfl] at done ⊢
  refine ⟨by omega, lo, ?_⟩
  by_cases one : shift i < 3
  · simp only [one, if_true, List.nil_append, selected (by omega : byteAt tape (offset i) < 65536)] at done ⊢
    exact done
  · rw [if_neg one] at room
    have hi : byteAt tape (offset i + 1) < 256 := UInt8.toNat_lt _
    obtain ⟨join, bound⟩ := pair lo hi
    simp only [one, if_false, List.cons_append, List.nil_append, Trace.reaches,
      join, selected bound, true_and] at done ⊢
    exact ⟨add_fits (by omega), hi, done⟩

/-- Only bytes 24..151 of Output can hold slot owners. -/
def ownerPtr (out s : Nat) := out + 24 + 2*s

def installed (out base i slot : Nat) : List Event :=
  [.read 8 out base, .write 2 (ownerPtr out slot) i, .write 8 (out+152) (base+slot*2048)]

def address (tape : ByteArray) (base pos : Nat) :=
  base + Physical.address (pageSlot wordRead tape) pos

def events (tape : ByteArray) (out base start pos : Nat) :=
  let i := pos/2048
  let s := pageSlot wordRead tape i
  .read 4 (out+8) pos ::
    if pos%2048 = 0 then RVSlot.events tape out start i ++ installed out base i s
    else [.read 8 (out+152) (base+s*2048)]

private theorem returned {out base i slot : Nat} (record : out+160 ≤ 2^64)
    (present : i*2048 < 4000000) (bound : slot < 64) (room : base+slot*2048 < 2^64) :
    (install rv out i 0 slot).matches (installed out base i slot) (base+slot*2048) := by
  have twice : slli slot 1 = 2*slot := by
    rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have delta : sllw slot 11 = slot*2048 := by
    have tiny := Nat.mul_lt_mul_of_pos_right bound (by decide : 0 < 2^11)
    rw [sllw, slli, show 11 % 32 = 11 by decide, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (Nat.lt_trans tiny (by decide : 64 * 2^11 < 2^64)),
      Nat.mod_eq_of_lt (Nat.lt_trans tiny (by decide : 64 * 2^11 < 2^32)), sx,
      if_pos (Nat.lt_trans tiny (by decide : 64 * 2^11 < 2^(32-1)))]
  simp only [install, installed, ownerPtr, rv, Trace.matches, Trace.reaches, twice,
    delta, add, true_and]
  omega

/-- The resident case allocates the declared length. Only a paged
output requires a full 128 KiB buffer. -/
theorem address_bound {tape : ByteArray} {base pos size : Nat}
    (present : pos < size) (room : base+min size 131072 ≤ 2^64) :
    address tape base pos < 2^64 := by
  unfold address
  by_cases low : pos/2048 < 64
  · rw [Physical.address, pageSlot, if_pos low]
    omega
  · have := Physical.address_bound tape pos
    omega

/-- At the start of a page no value of current is assumed. On subsequent
fragments only the carried pointer and position are read. -/
theorem call_destination (regs : Registers) {body physical h out base start pos}
    (ok : admit body physical = some h) (present : pos < h.size)
    (record : out+160 ≤ 2^64) (room : base+min h.size 131072 ≤ 2^64)
    (backing : start+h.tape.length ≤ 2^64) :
    (call destinationBytes 32 out (regs 11) regs).matches
      (events (schedule h) out base start pos) (address (schedule h) base pos) := by
  have limit := (prefix_bounds ok).2.1
  have addr := address_bound (tape := schedule h) present room
  have page : pos/2048*Native.page < h.size := by unfold Native.page; omega
  have len : (schedule h).size = h.tape.length := by simp [schedule, ByteArray.size]
  rw [call, execute]
  change (effects rv out).matches _ _
  rw [effects, events, Trace.matches, Trace.reaches]
  refine ⟨rfl, add_fits (by omega), by omega, ?_⟩
  have low : rv.mask pos 2047 = pos%2048 := Nat.and_two_pow_sub_one_eq_mod _ 11
  have high : rv.right pos 11 = pos/2048 := Nat.shiftRight_eq_div_pow _ _
  simp only [low, high, address, Physical.address] at addr ⊢
  by_cases edge : pos%2048 = 0
  · rw [if_pos edge, if_pos edge, edge, Nat.add_zero]
    rw [edge, Nat.add_zero] at addr
    apply lookup_eq _ _ record (by rwa [len]) rfl (Nat.lt_of_lt_of_le page limit)
      (by rw [len]; exact read_bounds ok page)
    rw [wire_eq]
    exact returned record (Nat.lt_of_lt_of_le page limit) (pageSlot_bound _ _) addr
  · rw [if_neg edge, if_neg edge, Trace.reaches]
    generalize pageSlot wordRead (schedule h) (pos/2048) = s at addr ⊢
    rw [← Nat.add_assoc] at addr
    refine ⟨rfl, add_fits (by omega), Nat.lt_of_le_of_lt (Nat.le_add_right _ _) addr, ?_⟩
    change add (base+s*2048) (pos%2048) = _
    rw [add, Nat.mod_eq_of_lt addr, Nat.add_assoc]

end RegScript.RVDestination
