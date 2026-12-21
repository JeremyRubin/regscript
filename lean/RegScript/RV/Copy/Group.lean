import RegScript.RV.Copy.Symbol
import RegScript.RV.Copy.Source

namespace RegScript.RVCopyLiterals
open RV64 Zstd RestrictedC

theorem TableAt.same {m m' : RAM} {work : Nat} {tree : Huffman}
    (stored : TableAt m work tree) (filled : Filled tree)
    (same : ∀ i, work+5120 ≤ i → i < work+9216 → m' i = m i) : TableAt m' work tree := by
  intro i c found
  have index := (List.getElem?_eq_some_iff.mp found).choose
  rw [filled.2.1] at index
  have limit : 2^tree.log ≤ 2048 := Nat.pow_le_pow_right (n := 2) (by decide) filled.1
  exact (read_same _ _ fun p _ _ => same p (by omega) (by omega)).trans (stored i c found)

private theorem appended_cons {old output : ByteArray} {m : RAM} {dst n : Nat} {b : UInt8}
    (head : m dst = b) (tail : Appended (old.push b) output m (dst+1) n) :
    Appended old output m dst (n+1) := by
  have size := tail.size
  rw [ByteArray.size_push] at size
  have prior := tail.prior
  rw [ByteArray.size_push] at prior
  refine ⟨by omega, ?_, ?_⟩
  · have sub := congrArg (fun a : ByteArray => a.extract 0 old.size) prior

    rw [ByteArray.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_eq_left (by omega)] at sub
    rw [sub]
    apply ByteArray.ext
    rw [ByteArray.data_extract, ByteArray.data_push]
    change (old.data.push b).extract 0 old.data.size = old.data
    simp
  · intro i hi
    cases i with
    | zero =>
      have byte := congrArg (fun a : ByteArray => a[old.size]?) prior

      rw [getElem?_pos _ _ (by rw [ByteArray.size_extract]; omega),
        ByteArray.getElem_extract, getElem?_pos _ _ (by rw [ByteArray.size_push]; omega)]
        at byte
      simp only [Nat.zero_add] at byte
      rw [Nat.add_zero, Nat.add_zero, head, getElem?_pos _ _ (by omega), byte]
      exact congrArg some (Array.getElem_push_eq (xs := old.data) (x := b))
    | succ i =>
      have got := tail.bytes i (by omega)
      rw [ByteArray.size_push, show old.size+1+i = old.size+(i+1) by omega,
        show dst+1+i = dst+(i+1) by omega] at got
      exact got

/-- The hardware debits the bit cursor only after writing the group.
If an earlier symbol already exceeded the budget, later symbols cannot
turn the failed scalar decode into a successful one. -/
private def pending (tree : Huffman) (input : ByteArray) (left used : Nat)
    (old : ByteArray) (n : Nat) :=
  if used ≤ left then scalar (prepareTable tree.runs) tree.log input (left-used) old n else none

private theorem pending_step {tree : Huffman} {input : ByteArray} {left used : Nat}
    {c : Code} (old : ByteArray) (n : Nat)
    (short : tree.log ≤ 11) (room : used+11 ≤ 55) (width : c.bits.toNat ≤ 11)
    (picked : prepareTable tree.runs (copyProgram.index (look input left) used tree.log) = some c) :
    pending tree input left used old (n+1) =
      pending tree input left (used+c.bits.toNat) (old.push c.symbol) n := by
  unfold pending
  by_cases valid : used ≤ left
  · have index : copyProgram.index (look input left) used tree.log =
        lookField (look input left) used tree.log := by
      simp only [LiteralCopy.index, copyProgram, lookField, FieldProgram.eval, FieldProgram.rest,
        fieldProgram, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show 1 + (64-1-tree.log) = 64-tree.log by omega]
    rw [index, lookField_padded _ _ _ _ (by omega) valid] at picked
    rw [if_pos valid, scalar]
    erw [picked]
    simp [width, Nat.sub_sub, show c.bits.toNat ≤ left-used ↔ used+c.bits.toNat ≤ left by omega]
  · rw [if_neg valid, if_neg (by omega)]

variable (exit : Nat → Nat → Registers → Trace)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
private theorem drive_remaining {s : Registers} {mem : RAM} {tree : Huffman}
    {f work dst used left n : Nat} {input : ByteArray} (k : Nat) (old : ByteArray)
    (frame : s 11 = f) (target : s 12 = dst) (limit : s 30 = dst+n)
    (current : s 7 = slli (look input left) used) (debit : s 29 = used)
    (bits : s 14 = 64) (offset : s 15 = 4096)
    (backed : f+12 ≤ 2^64) (space : work+9216 ≤ 2^64) (fits : dst+n < 2^64)
    (frameAway : dst+n ≤ f ∨ f+12 ≤ dst)
    (tableAway : dst+n ≤ work+5120 ∨ work+9216 ≤ dst)
    (budget : used+11*n ≤ 55)
    (logAt : readLE mem 4 (f+8) = tree.log) (workAt : readLE mem 8 f = work)
    (stored : TableAt mem work tree) (filled : Filled tree) :
    ∃ t after output, (region rv exit (k+15*n) (if n = 0 then 135 else 120) s).drive mem =
        (region rv exit k 135 t).drive after ∧
      t 7 = slli (look input left) (t 29) ∧ t 12 = dst+n ∧
      used+n ≤ t 29 ∧ t 29 ≤ used+11*n ∧
      (∀ i, i ∉ [7,12,18,19,29,31] → t i = s i) ∧
      (∀ i, i < dst ∨ dst+n ≤ i → after i = mem i) ∧
      Appended old output after dst n ∧
      pending tree input left used old n =
        if t 29 ≤ left then some (left-t 29, output) else none := by
  induction n generalizing s mem dst used old with
  | zero =>
    refine ⟨s, mem, old, rfl, by rw [debit, current], target, by omega, by omega,
      fun _ _ => rfl, fun _ _ => rfl, ⟨rfl, by simp, by simp⟩, ?_⟩
    simp [pending, scalar, debit]
  | succ n ih =>
    obtain ⟨positive, short, c, picked, nonempty, width, entry⟩ :=
      stored.lookup filled (look input left) used
    obtain ⟨t, step, shifted, advanced, consumed, fixed⟩ :=
      drive_symbol exit (k+15*n) c frame target limit current debit bits offset
        backed space (by omega) fits positive short (by omega) width logAt workAt entry
    let next := storeLE mem 1 dst c.symbol.toNat
    have same (i : Nat) (away : i ≠ dst) : next i = mem i :=
      store_outside _ _ _ _ _ (by omega)
    have logNext : readLE next 4 (f+8) = tree.log :=
      (read_same _ _ fun i _ _ => same i (by omega)).trans logAt
    have workNext : readLE next 8 f = work :=
      (read_same _ _ fun i _ _ => same i (by omega)).trans workAt
    have tableNext : TableAt next work tree :=
      stored.same filled (fun i _ _ => same i (by omega))
    have equal : dst+1+n = dst+(n+1) := by omega
    obtain ⟨u, after, output, rest, word, dest, lo, hi, kept, outside, appended, model⟩ :=
      ih (s := t) (dst := dst+1) (old.push c.symbol)
        ((fixed 11 (by decide)).trans frame) advanced
        ((fixed 30 (by decide)).trans (limit.trans equal.symm)) shifted consumed
        ((fixed 14 (by decide)).trans bits) ((fixed 15 (by decide)).trans offset)
        (by omega) (by omega) (by omega) (by omega) logNext workNext tableNext
    have byte : after dst = c.symbol := by
      rw [outside dst (by omega)]
      simp [next, storeLE]
    refine ⟨u, after, output, ?_, word, dest.trans equal, by omega, by omega,
      fun i keep => (kept i keep).trans (fixed i keep), ?_,
      appended_cons byte appended, ?_⟩
    · rw [Nat.mul_succ, ← Nat.add_assoc, if_neg (by omega), step]
      rw [show (if dst+1 ≠ dst+(n+1) then 120 else 135 : Nat) =
        (if n = 0 then 135 else 120) by split <;> split <;> omega]
      exact rest
    · intro i away
      exact (outside i (by omega)).trans (same i (by omega))
    · rw [pending_step old n short (by omega) width picked, model]

/-- Run a complete group from the first lookup to the debit check.
The group writes every decoded symbol before testing the remaining
bit count. An overrun therefore still has a precise RAM effect. -/
theorem drive_group {s : Registers} {mem : RAM} {tree : Huffman}
    {f work dst left n : Nat} {input : ByteArray} (k : Nat) (old : ByteArray)
    (frame : s 11 = f) (target : s 12 = dst) (limit : s 30 = dst+n)
    (current : s 7 = look input left) (debit : s 29 = 0)
    (bits : s 14 = 64) (offset : s 15 = 4096)
    (backed : f+12 ≤ 2^64) (space : work+9216 ≤ 2^64) (fits : dst+n < 2^64)
    (frameAway : dst+n ≤ f ∨ f+12 ≤ dst)
    (tableAway : dst+n ≤ work+5120 ∨ work+9216 ≤ dst)
    (nonempty : 0 < n) (chunk : n ≤ 5)
    (logAt : readLE mem 4 (f+8) = tree.log) (workAt : readLE mem 8 f = work)
    (stored : TableAt mem work tree) (filled : Filled tree) :
    ∃ t after output, (region rv exit (k+15*n) 120 s).drive mem =
        (region rv exit k 135 t).drive after ∧
      t 7 = slli (look input left) (t 29) ∧ t 12 = dst+n ∧
      n ≤ t 29 ∧ t 29 ≤ 11*n ∧
      (∀ i, i ∉ [7,12,18,19,29,31] → t i = s i) ∧
      (∀ i, i < dst ∨ dst+n ≤ i → after i = mem i) ∧
      Appended old output after dst n ∧
      grouped (prepareTable tree.runs) tree.log input left old n =
        if t 29 ≤ left then some (left-t 29, output) else none := by
  have ready : s 7 = slli (look input left) 0 := by
    rw [current, slli, Nat.shiftLeft_zero, look_eq]
    exact (Nat.mod_mod _ _).symm
  have result := drive_remaining exit k old frame target limit ready debit bits offset
    backed space fits frameAway tableAway (by omega) logAt workAt stored filled
  rw [grouped_eq _ _ _ _ _ _ filled.1]
  simpa only [if_neg (Nat.ne_of_gt nonempty), Nat.zero_add, pending, if_pos (Nat.zero_le left),
    Nat.sub_zero] using result

end RegScript.RVCopyLiterals
