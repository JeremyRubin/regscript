import RegScript.RV.Copy.Iteration
import RegScript.RV.Copy.Window

namespace RegScript.RVCopyLiterals
open RV64 Zstd

variable (exit : Nat → Nat → Registers → Trace)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Execute any positive number of symbols from one reverse stream.
Each trip writes at most five bytes. Failure preserves everything
outside the requested span and bit cursor, including the stack. -/
theorem drive_groups {s : Registers} {mem : RAM} {tree : Huffman} {input : ByteArray}
    {ptr base f work dst count left k fuel : Nat} (old : ByteArray)
    (start : AtGroup s ptr f dst count left)
    (w : Window mem tree input ptr base f work dst count left)
    (nonempty : 0 < count) (budget : k+143*count ≤ fuel) :
    ∃ j t after, k ≤ j ∧ PreservesGroup s t ∧
      (∀ p, Outside ptr dst count p → after p = mem p) ∧
      match grouped (prepareTable tree.runs) tree.log input left old count with
      | none => (region rv exit fuel 69 s).drive mem = (region rv exit j 153 t).drive after
      | some (bits, output) =>
        (region rv exit fuel 69 s).drive mem = (region rv exit j 141 t).drive after ∧
        AtGroup t ptr f (dst+count) 0 bits ∧ readLE after 4 (ptr+24) = bits ∧
        Appended old output after dst count := by
  induction count using Nat.strongRecOn generalizing s mem dst left old fuel with
  | ind count ih =>
    have frame := w.frameAway
    have table := w.tableAway
    have addr := w.recordAway
    have room := w.room
    have small := w.fits
    let n := min 5 count
    have positive : 0 < n := by unfold n; omega
    have le : n ≤ count := Nat.min_le_right _ _
    obtain ⟨j, t, a, used, mid, slack, _, _, dest, keep, outside, bytes, model, step⟩ :=
      drive_iteration exit (fuel-143) input old start.pos start.pending start.cursor start.frame
        start.target start.small start.bits start.offset start.width w.record w.buffer w.backed
        w.fits nonempty w.bounded w.header w.space (by omega) (by omega) (by omega)
        (by omega) w.address w.remaining w.data w.logAt w.workAt w.stored w.filled
    rw [show fuel-143+143 = fuel by omega] at step
    have first (p : Nat) (away : Outside ptr dst count p) : a p = mem p :=
      outside p (by unfold Outside at away; omega)
    have enough : k ≤ j := by omega
    have splitAt :
        grouped (prepareTable tree.runs) tree.log input left old count =
          (grouped (prepareTable tree.runs) tree.log input left old n).bind fun part =>
            grouped (prepareTable tree.runs) tree.log input part.1 part.2 (count-n) := by
      rw [← grouped_append w.filled, Nat.add_sub_of_le le]
    by_cases ok : used ≤ left
    · rw [if_pos ok] at model step
      obtain ⟨ran, len, bits⟩ := step
      let next := storeLE a 4 (ptr+24) (left-used)
      have same (p : Nat) (away : p < ptr+24 ∨ ptr+28 ≤ p) : next p = a p :=
        store_outside _ _ _ _ _ away
      have kept (p : Nat) (away : Outside ptr dst count p) : next p = mem p :=
        (same p away.2).trans (first p away)
      have appended : Appended old mid next dst n := bytes.same fun i hi => same _ (by omega)
      have ready := start.next keep dest len bits
      have active : Window next tree input ptr base f work (dst+n) (count-n) (left-used) :=
        w.advance le outside
      by_cases last : count-n = 0
      · have done : min 5 count = count := by change n = count; omega
        rw [if_pos last] at ran
        rw [done] at model ready
        rw [show n = count from done] at appended
        rw [Nat.sub_self] at ready
        refine ⟨j, t, next, enough, keep, kept, ?_⟩
        rw [model]
        exact ⟨ran, ready, active.remaining, appended⟩
      · rw [if_neg last] at ran
        obtain ⟨l, u, b, reserve, preserved, rest, result⟩ :=
          ih (count-n) (by omega) mid (fuel := j) ready active (by omega) (by omega)
        refine ⟨l, u, b, reserve, fun i hi => (preserved i hi).trans (keep i hi), ?_, ?_⟩
        · intro p away
          exact (rest p (by unfold Outside at away ⊢; omega)).trans (kept p away)
        · rw [splitAt, model, Option.bind_some, ran]
          dsimp only
          cases eq : grouped (prepareTable tree.runs) tree.log input (left-used) mid (count-n) with
          | none => rw [eq] at result; exact result
          | some pair =>
            obtain ⟨bits', out⟩ := pair
            rw [eq] at result
            obtain ⟨run, final, cursor, written⟩ := result
            have joined := appended.join written (fun i hi => rest _ (by unfold Outside; omega))
            rw [Nat.add_sub_of_le le] at joined
            rw [Nat.add_assoc, Nat.add_sub_of_le le] at final
            exact ⟨run, final, cursor, joined⟩
    · rw [if_neg ok] at model step
      refine ⟨j, t, a, enough, keep, first, ?_⟩
      rw [splitAt, model]
      exact step

end RegScript.RVCopyLiterals
