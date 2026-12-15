import RegScript.NanoBankProgram
import RegScript.NanoBank
open RegScript.NanoBase
namespace RegScript.NanoBase.BankProgram

private theorem readRange (v n start : Nat) :
    (List.range n).reverse.foldl (fun p i => 2*p + (v.testBit i).toNat) start =
      start * 2^n + v%2^n := by
  induction n generalizing start with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.foldl_cons]
    rw [ih, Nat.mod_pow_succ, Nat.pow_succ, Nat.toNat_testBit, Nat.add_mul]
    ac_rfl

def field (v : Fin (bits b) → Bool) (start width : Nat) :=
  (List.range width).reverse.foldl (fun p i => 2*p +
    (if h : start+i < bits b then v ⟨start+i,h⟩ else false).toNat) 0

private theorem field_eq (v : Fin (bits b) → Bool) (start width n : Nat)
    (g : ∀ i, i < width → (if h : start+i < bits b then v ⟨start+i,h⟩ else false) = n.testBit i) :
    field v start width = n%2^width := by
  have all := readRange n width 0
  simp only [Nat.zero_mul, Nat.zero_add] at all
  rw [←all, field]
  generalize h : (List.range width).reverse = is
  have inside : ∀ i ∈ is, i < width := by simp [←h]
  clear h all
  generalize (0 : Nat) = initial
  induction is generalizing initial with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, g i (inside i (by simp))]
    exact ih (fun k mem => inside k (by simp [mem])) _

def decodeRow (b : Nat) (v : Fin (bits b) → Bool) : Bytes :=
  List.ofFn fun i : Fin (field v 1 10) => (field v (11+8*i.val) 8).toUInt8

theorem encodedLength (b : Nat) (xs : Bytes) (bounded : xs.length ≤ 520) :
    field (encodeValue b xs) 1 10 = xs.length := by
  rw [field_eq _ _ _ xs.length, Nat.mod_eq_of_lt (by omega)]
  intro i hi
  simp [encodeValue, show 1+i < bits b by unfold bits; omega,
    show 1+i ≤ 10 by omega]

theorem decode_encode (b : Nat) (xs : Bytes) (fit : xs.length ≤ b) (bounded : xs.length ≤ 520) :
    decodeRow b (encodeValue b xs) = xs := by
  apply List.ext_getElem
  · simp [decodeRow, encodedLength b xs bounded]
  · intro i h hi
    simp only [decodeRow, List.getElem_ofFn]
    rw [field_eq _ _ _ xs[i].toNat, Nat.mod_eq_of_lt (show xs[i].toNat < 2^8 from xs[i].toNat_lt)]
    · simp
    · intro j hj
      have within : 11+8*i+j < bits b := by unfold bits; omega
      simp [within, encodeValue, show ¬11+8*i+j ≤ 10 by omega,
        show 11+8*i+j-11 = 8*i+j by omega, show (8*i+j)/8 = i by omega,
        show (8*i+j)%8 = j by omega, List.getElem?_eq_getElem hi]

theorem age_initial (c b : Nat) (xs : List Bytes) (v : Bytes) (idx : UInt64) :
    ageValue (initial c b v xs idx) = idx.toNat := by
  have same : (List.finRange 64).reverse.map Fin.val = (List.range 64).reverse := by decide +kernel
  have spec := readRange idx.toNat 64 0
  rw [←same, List.foldl_map] at spec
  simpa [ageValue, initial, Compile.view_pack, inp, age, Nat.mod_eq_of_lt idx.toNat_lt] using spec

theorem input_initial (c b : Nat) (xs : List Bytes) (v : Bytes) (idx : UInt64) :
    Compile.view (initial c b v xs idx) (inp c) = encodeValue b v := by
  funext j; simp [initial, Compile.view_pack]

theorem length_field (f : Frame (rows c * bits b)) :
    lengthValue f (List.finRange 10).reverse 0 = field (Compile.view f (inp c)) 1 10 := by
  have same : (List.finRange 10).reverse.map Fin.val = (List.range 10).reverse := by decide +kernel
  rw [field, ←same, List.foldl_map]
  generalize (List.finRange 10).reverse = is
  generalize (0 : Nat) = n
  induction is generalizing n with
  | nil => rfl
  | cons i is ih =>
    simp [lengthValue, lenBit, show 1+i.val < bits b by unfold bits; omega, ih]

theorem readSlot (c b : Nat) (xs : List Bytes) (v : Bytes) (idx : UInt64) (r : Fin c) :
    Compile.view (initial c b v xs idx) (slot r) =
      (xs[r.val]?.map (encodeValue b)).getD (fun _ => false) := by
  funext j
  simp only [initial, Compile.view_pack]
  have v0 : slot r ≠ inp c := by intro h; have := congrArg Fin.val h; simp [slot, inp] at this
  have v2 : slot r ≠ age c := by intro h; have := congrArg Fin.val h; simp [slot, age] at this; omega
  rw [if_neg v0, if_neg v2]
  simp only [↓reduceIte, slot, show ¬3+r.val < 3 by omega,
    show 3+r.val-3 = r.val by omega]
  cases xs[r.val]? <;> rfl

def scalarPeek (b : Nat) (xs : List Bytes) (idx : UInt64) : Option Bytes :=
  let c := xs.length
  let f := initial c b [] xs.reverse idx
  (run (compile c b true [.peek]) f).map (fun g => decodeRow b (Compile.view g (out c)))

theorem scalarPeek_eq (b : Nat) (xs : List Bytes) (idx : UInt64)
    (sizes : ∀ x ∈ xs, x.length ≤ b ∧ x.length ≤ 520) :
    scalarPeek b xs idx = BankStorage.peek xs idx.toNat := by
  let f := initial xs.length b [] xs.reverse idx
  change ((run (compile xs.length b true [.peek]) f).map _) = _
  rw [compile_eq]; simp only [List.foldlM_cons, List.foldlM_nil]
  rw [peek_frame]
  have address := age_initial xs.length b xs.reverse [] idx
  change ageValue f = _ at address
  rw [address]
  by_cases inside : idx.toNat < xs.length
  · let r : Fin xs.length := ⟨idx.toNat, inside⟩
    have loc : (slots xs.length)[idx.toNat]? = some (slot r) := by simp [slots, inside, r]
    let v := xs.reverse[idx.toNat]'(by simpa using inside)
    have member : v ∈ xs := List.mem_reverse.mp (List.getElem_mem _)
    have val : Compile.view f (slot r) = encodeValue b v := by
      rw [readSlot]; simp [r, inside, v]
    have occupied : Compile.view f (slot r) (live (b := b) (slot r)).2 = true := by
      rw [val]; simp [encodeValue, live, (sizes v member).2]
    simp [loc, occupied, read_write, val, BankStorage.peek, v, inside]
    exact decode_encode _ _ (sizes _ (List.getElem_mem _)).1 (sizes _ (List.getElem_mem _)).2
  · have none : (slots xs.length)[idx.toNat]? = none := by simp [slots, inside]
    simp [none, BankStorage.peek, inside]

/-- Release admission bounds the cell width and bank age. Extend the
function to arbitrary mathematical states for the total service theorem.
The packed implementation below is proved equal on both domains. -/
def peek (xs : List Bytes) (age : Nat) : Option Bytes :=
  if age < UInt64.size && xs.all (fun x => x.length ≤ 520) then scalarPeek 520 xs age.toUInt64
  else Bank.peek xs age

theorem peek_eq : peek = BankStorage.peek := by
  funext xs age
  unfold peek
  split
  · rename_i valid
    obtain ⟨small, cells⟩ := Bool.and_eq_true_iff.mp valid
    have h : age < UInt64.size := of_decide_eq_true small
    rw [scalarPeek_eq _ _ _ (fun x hx => by have g := List.all_eq_true.mp cells x hx; simpa using g)]
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  · rw [Bank.peek_eq]

@[csimp] theorem peek_packed : peek = Bank.peek := peek_eq.trans Bank.peek_eq.symm

end RegScript.NanoBase.BankProgram
