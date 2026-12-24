import ZstdTableCode
import Link.Effects

/-! Route each two-bit mode at sequence_table. Reusing a table reads
  only the low bit of Frame.have_sequences and leaves RAM unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def logAddress (w : Registers) := w 10+w 13*4+12
def upper (w : Registers) := put (enter rv w) 13 2

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m : RAM} {start build fuel pc : Nat}

theorem alignedLink (hit : Link.AtPC text domain s fuel start w m) (link : w 1 = address pc) :
    jalrTarget (w 1) 0 = address pc := by
  obtain ⟨_, _, ready, _⟩ := hit
  obtain ⟨word, val, _⟩ := ready.gprs ⟨0, by decide⟩
  change word.toNat = w 1 at val
  rw [link] at val ⊢
  exact target_aligned (val ▸ word.isLt) (by unfold address origin; omega)

theorem enter.keep (w : Registers) : Preserved w (enter rv w) := by
  intro i q
  have away : i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 := by simp [volatile] at q; omega
  simp only [enter, put, away, ↓reduceIte]

theorem upper.keep (w : Registers) : Preserved w (upper w) :=
  (enter.keep w).trans (Preserved.put_reg _ _ _ rfl)

private theorem values (op : Alu) (w : Registers) :
    enter op w 16 = op.left (w 13) 2 ∧
    enter op w 15 = op.plus (op.plus (w 10) (op.left (w 13) 2)) 12 ∧
    enter op w 17 = op.plus 0 1 := ⟨rfl,rfl,rfl⟩

theorem enter.offset (index : w 13 < 3) : enter rv w 16 = w 13*4 := by
  rw [(values rv w).1]
  change slli _ 2 = _
  rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

theorem enter.log (index : w 13 < 3) (bound : logAddress w < 2^64) :
    enter rv w 15 = logAddress w := by
  rw [(values rv w).2.1, ← (values rv w).1, enter.offset index]
  simp only [rv, add, logAddress] at *
  omega

private theorem sign {mode : Nat} (bound : mode < 4) :
    rv.signedKey (rv.plus 0 1) < rv.signedKey mode ↔ 1 < mode :=
  (show ∀ i : Fin 4, rv.signedKey (rv.plus 0 1) < rv.signedKey i.val ↔ 1 < i.val
    by decide +kernel) ⟨mode,bound⟩

theorem Code.lower (code : Code (loadLinked text 0) start build) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (mode : w 14 ≤ 1) :
    Link.AtPC text domain s (fuel+6) (if w 14 ≠ 0 then start+46 else start+6) (enter rv w) m := by
  have step := code.entry rv w
  dsimp only at step
  rw [(values rv w).2.2, if_neg (fun bad => Nat.not_lt.mpr mode ((sign (by omega)).mp bad))] at step
  apply (hit.then_tail image (by decide) step).then_segment image (k := 1) (by decide)
  rw [code.low, show enter rv w 14 = w 14 from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.higher (code : Code (loadLinked text 0) start build) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (mode : 1 < w 14) (bound : w 14 < 4) :
    Link.AtPC text domain s (fuel+7) (if w 14 ≠ 2 then start+67 else start+33) (upper w) m := by
  have step := code.entry rv w
  dsimp only at step
  rw [(values rv w).2.2, if_pos ((sign bound).mpr mode)] at step
  apply (hit.then_tail image (by decide) step).then_segment image (k := 2) (by decide)
  rw [code.high, show enter rv w 14 = w 14 from rfl, show rv.plus 0 2 = 2 from rfl]
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.repeatTable (code : Code (loadLinked text 0) start build) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (link : w 1 = address pc)
    (mode : w 14 = 3) (bound : w 10+36 < 2^64) (flag : Mapped domain 1 (w 10+36)) :
    ∃ r, Preserved w r ∧ r 10 = readLE m 1 (w 10+36)%2 ∧
      Link.AtPC text domain s (fuel+10) pc r m := by
  have begin := code.higher image hit (by omega) (by omega)
  rw [if_pos (by omega)] at begin
  let x := readLE m 1 (w 10+36)
  refine ⟨put (put (upper w) 10 x) 10 (rv.mask x 1), ?_, Nat.and_two_pow_sub_one_eq_mod x 1, ?_⟩
  · exact ((upper.keep w).trans (Preserved.put_reg _ _ _ rfl)).trans (Preserved.put_reg _ _ _ rfl)
  apply begin.then_segment image (k := 3) (by decide)
  rw [code.reuse, show upper w 10 = w 10 from rfl,
    show rv.plus (w 10) 36 = w 10+36 from Nat.mod_eq_of_lt bound,
    (upper.keep w) 1 rfl, alignedLink hit link]
  refine Link.Reaches.load flag (show readLE m 1 _ = x from rfl) ?_
  rw [dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

theorem Code.reject (code : Code (loadLinked text 0) start build) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+70) t m) (link : w 1 = address pc)
    (same : Preserved w t) :
    ∃ r, Preserved w r ∧ r 10 = 0 ∧ Link.AtPC text domain s (fuel+2) pc r m := by
  have step := code.fail rv t
  rw [alignedLink hit ((same 1 rfl).trans link), dispatch_zero] at step
  exact ⟨_, same.trans (Preserved.put_reg _ _ _ rfl), rfl, hit.then_tail image (by decide) step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
