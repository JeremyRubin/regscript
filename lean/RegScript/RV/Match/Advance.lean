import RegScript.RV.Match.Frame

/-! Advancing the output inside emit_paged_match. The position store
precedes both the optional size check and the visitor. Word 38 is
shared by the direct path and a returning visitor. -/
namespace RegScript.RVPagedMatch
open RV64

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

abbrev Visit (visitor stop size : Nat) : Prop :=
  visitor ≠ 0 ∧ (stop%2048 = 0 ∨ stop = size)

def advanceEvents (out pos n size visitor : Nat) : List Event :=
  .read 4 (out+8) pos :: .read 8 (out+160) visitor :: .write 4 (out+8) (pos+n) ::
    if visitor ≠ 0 ∧ (pos+n)%2048 ≠ 0 then [.read 4 (out+12) size] else []

def visitorEvents (out arg current : Nat) : List Event :=
  [.read 8 (out+152) current, .read 8 (out+168) arg]

def VisitRequest (s : Registers) (visitor arg current pos n : Nat) : Trace → Prop
  | .tail target t =>
    target = visitor ∧ t 1 = address 38 ∧ t 10 = arg ∧ t 11 = pos/2048*2048 ∧
      t 12 = current ∧ t 13 = pos+n-pos/2048*2048 ∧
      ∀ i, (i < 10 ∨ 17 < i) → i ≠ 1 → t i = s i
  | _ => False

private theorem resume_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+2) 38 s =
      let left := m.subWord (s 26) (s 8)
      let t := put s 26 left
      if left = 0 then execute m code k 207 t else execute m code k 40 t := by rfl

theorem sub_small {a b : Nat} (le : b ≤ a) (cap : a ≤ 4000000) :
    rv.subWord a b = a-b := by
  change subw a b = _
  unfold subw sx
  split <;> omega

/-- Both paths subtract exactly the fragment just emitted. -/
theorem advance_resume {s : Registers} {k n len : Nat}
    (piece : s 8 = n) (left : s 26 = len) (fits : n ≤ len) (limit : len ≤ 4000000) :
    execute rv code (k+2) 38 s =
      execute rv code k (if len = n then 207 else 40) (put s 26 (len-n)) := by
  rw [resume_step, piece, left, sub_small fits limit]
  dsimp only
  by_cases done : len = n
  · rw [if_pos done, if_pos (by omega)]
  · rw [if_neg done, if_neg (by omega)]

def updated (s : Registers) (pos visitor stop : Nat) :=
  put (put (put s 10 pos) 14 visitor) 11 stop

theorem advance_step (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+10) 194 s =
      .read 4 (m.plus (s 18) 8) fun old =>
      .read 8 (m.plus (s 18) 160) fun visitor =>
        let pos := m.signed 32 old
        let stop := m.addWord pos (s 8)
        let t := updated s pos visitor stop
        .write 4 (m.plus (s 18) 8) (m.low stop) <|
        if visitor = 0 then execute m code (k+5) 38 t else
        let low := m.mask stop 2047
        let u := put t 12 low
        if low = 0 then execute m code (k+3) 29 u else
        .read 4 (m.plus (s 18) 12) fun size =>
          let v := put u 12 (m.signed 32 size)
          if stop = m.signed 32 size then execute m code (k+1) 29 v
          else execute m code k 38 v := by rfl

/-- The bounded cursor and length keep the signed word operations
exact. The initial reads and cursor update use only x10 through x17. -/
theorem advance_values (s : Registers) (visitor : Nat) {pos n size : Nat}
    (space : pos+n ≤ size) (cap : size ≤ 4000000) :
    rv.signed 32 pos = pos ∧ rv.addWord pos n = pos+n ∧ rv.low (pos+n) = pos+n ∧
      rv.mask (pos+n) 2047 = (pos+n)%2048 ∧ rv.signed 32 size = size ∧
      Unchanged s (updated s pos visitor (pos+n)) 10 17 := by
  refine ⟨if_pos (by omega), ?_, Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod _ 11, if_pos (by omega), ?_⟩
  · change addw pos n = _
    unfold addw sx
    split <;> omega
  · unfold updated
    repeat first | exact .refl _ _ _ | refine Unchanged.write ?_ (by decide)

theorem advance_dispatch {s : Registers} {k out pos n size visitor : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (record : out+176 ≤ 2^64) (target : visitor < 2^64)
    (space : pos+n ≤ size) (cap : size ≤ 4000000)
    (output : s 18 = out) (piece : s 8 = n)
    (next : ∀ j t, k + (if Visit visitor (pos+n) size then 1 else 0) ≤ j →
      Unchanged s t 10 17 → t 10 = pos → t 11 = pos+n → t 14 = visitor →
      (execute rv code j (if Visit visitor (pos+n) size then 29 else 38) t).reaches rest finish) :
    (execute rv code (k+10) 194 s).reaches
      (advanceEvents out pos n size visitor ++ rest) finish := by
  obtain ⟨old, inc, low, bits, count, keep⟩ := advance_values s visitor space cap
  rw [advance_step, output, piece]
  simp only [advanceEvents, List.cons_append, Trace.reaches]
  refine ⟨trivial, add_fits (by omega), by omega, trivial, add_fits (by omega), target,
    trivial, add_fits (by omega), ?_, ?_⟩
  · rw [old, inc, low]
  rw [old, inc, bits]
  by_cases off : visitor = 0
  · rw [if_pos off, if_neg (by simp [off]), List.nil_append]
    simp only [if_neg (show ¬Visit visitor (pos+n) size by simp [Visit, off])] at next
    exact next (k+5) _ (by omega) keep rfl rfl rfl
  rw [if_neg off]
  have lowKeep := keep.write (d := 12) (v := (pos+n)%2048) (by decide)
  by_cases edge : (pos+n)%2048 = 0
  · rw [if_pos edge, if_neg (by simp [edge]), List.nil_append]
    simp only [if_pos (show Visit visitor (pos+n) size from ⟨off, .inl edge⟩)] at next
    exact next (k+3) _ (by omega) lowKeep rfl rfl rfl
  rw [if_neg edge, if_pos (And.intro off edge), List.cons_append, List.nil_append, Trace.reaches]
  refine ⟨rfl, add_fits (by omega), by omega, ?_⟩
  rw [count]
  have fullKeep := lowKeep.write (d := 12) (v := size) (by decide)
  by_cases last : pos+n = size
  · rw [if_pos last]
    simp only [if_pos (show Visit visitor (pos+n) size from ⟨off, .inr last⟩)] at next
    exact next (k+1) _ (by omega) fullKeep rfl rfl rfl
  · rw [if_neg last]
    simp only [if_neg (show ¬Visit visitor (pos+n) size by simp [Visit, edge, last])] at next
    exact next k _ (by omega) fullKeep rfl rfl rfl

/-- Skip the callback when it is disabled or when the page and output
are both unfinished. The shared latch either exits or resumes the loop. -/
theorem advance_next {s : Registers} {k out pos n len size visitor : Nat}
    {rest : List Event} {finish : Trace → Prop}
    (record : out+176 ≤ 2^64) (target : visitor < 2^64)
    (space : pos+n ≤ size) (cap : size ≤ 4000000)
    (output : s 18 = out) (piece : s 8 = n) (left : s 26 = len)
    (fits : n ≤ len) (limit : len ≤ 4000000) (quiet : ¬Visit visitor (pos+n) size)
    (next : ∀ j t, k ≤ j → (∀ i, (i < 10 ∨ 17 < i) → i ≠ 26 → t i = s i) →
      t 26 = len-n → (execute rv code j (if len = n then 207 else 40) t).reaches rest finish) :
    (execute rv code (k+12) 194 s).reaches
      (advanceEvents out pos n size visitor ++ rest) finish := by
  refine advance_dispatch (k := k+2) record target space cap output piece ?_
  intro j t fuel keep _ _ _
  rw [if_neg quiet] at fuel
  obtain ⟨i, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
  rw [if_neg quiet, advance_resume ((keep 8 (by decide)).trans piece)
    ((keep 26 (by decide)).trans left) fits limit]
  refine next i _ (by omega) ?_ rfl
  intro x away other
  rw [put, if_neg other, keep x away]

end RegScript.RVPagedMatch
