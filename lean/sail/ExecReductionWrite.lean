import ExecReductionWriteLoop

/-! The low three flag bits select the output width less one.
  Overflow goes straight to failure without invoking the writer. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace ReductionWrite

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel total width : Nat} {flags : UInt8}

private theorem beginLoop (active : ByteCaller domain v w pc m)
    (value : w 14 = total) (flagsReg : w 10 = flags.toNat) (bound : total < 2^32) :
    let width := flags.toNat%8+1
    Cursor domain v (setup rv w) pc m width ∧ (setup rv w) 12 = total ∧
      (setup rv w) 10 = base v+1568+(width-1) := by
  have := active.stack.top
  have := active.stack.fits 2
  have zeroExtend : rv.right (rv.left total 32) 32 = total := by
    simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have offset : rv.mask flags.toNat 7 = flags.toNat%8 := Nat.and_two_pow_sub_one_eq_mod _ 3
  have reg (op : Alu) :
      let t := setup op w
      t 10 = op.plus (op.plus (w 2) 1568) (op.mask (w 10) 7) ∧
      t 11 = op.plus (w 2) 1567 ∧ t 12 = op.right (op.left (w 14) 32) 32 ∧
      t 13 = op.plus (op.mask (w 10) 7) 1 := ⟨rfl, rfl, rfl, rfl⟩
  have held (op : Alu) : Frame domain v (setup op w) pc m := by
    unfold setup
    iterate 7 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨⟨⟨held rv, active.machine, active.dest, active.reader⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [(reg rv).2.2.2, flagsReg, offset]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [(reg rv).2.1, active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [(reg rv).2.2.1, value, zeroExtend]
  rw [(reg rv).1, active.sp, flagsReg, offset]
  simp only [rv, add]
  omega

private theorem overflowTest (positive : 1 ≤ width) :
    total >>> (8*(width-1)) ≥ 256 ↔ ¬ total < 256^width := by
  change 256 ≤ total >>> (8*(width-1)) ↔ _
  rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
    Nat.pow_mul, show 2^8 = 256 from rfl, ← Nat.pow_succ', Nat.succ_eq_add_one,
    Nat.sub_add_cancel positive, Nat.not_lt]

theorem run (code : ReductionWrite (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+809) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (value : w 14 = total) (flagsReg : w 10 = flags.toNat) (bound : total < 2^32) :
    let width := flags.toNat%8+1
    ∃ n u z, ByteCaller domain v u pc z ∧
      (∀ i, i < base v+1568 ∨ base v+1576 ≤ i → z i = m i) ∧
      if total < 256^width then
        u 12 = base v+1568 ∧ u 13 = (VM.bigEndian total width).length ∧
        SourceOp.Borrow domain z (base v+1568) (VM.bigEndian total width) ∧
        Link.AtPC text domain s n (start+513) u z
      else Link.AtPC text domain s n (start+825) u z := by
  let width := flags.toNat%8+1
  have positive : 1 ≤ width := Nat.succ_pos _
  have small : width ≤ 8 := by unfold width; omega
  have init := hit.then_tail image (by decide) (code.init rv w)
  obtain ⟨cur, word, dst⟩ := beginLoop active value flagsReg bound
  obtain ⟨_, t, a, live, top, kept, span, done⟩ :=
    code.loop image init cur word dst mapped positive small (by omega)
  let u := put t 10 (rv.plus 0 256)
  have after : ByteCaller domain v u pc a :=
    ⟨live.toFrame.put 10 _ (by decide), live.machine, live.dest, live.reader⟩
  have test := code.overflow rv t
  dsimp only at test
  rw [top, show put t 10 (rv.plus 0 256) 10 = 256 from rfl] at test
  dsimp only
  by_cases good : total < 256^width
  · rw [if_neg (fun h => (overflowTest positive).mp h good)] at test
    have args := (done.then_tail image (by decide) test).then_tail image (by decide) (code.args rv u)
    have ptr : rv.plus (u 2) 1568 = base v+1568 := by
      have := after.stack.top
      have := after.stack.fits 2
      rw [after.sp]
      exact Nat.mod_eq_of_lt (by omega)
    have size : t 13 = (VM.bigEndian total width).length := by
      simp [live.size, VM.bigEndian, width]
    unfold width at good
    simp only [if_pos good]
    exact ⟨_, _, a, ⟨after.toFrame.put 12 _ (by decide), after.machine, after.dest, after.reader⟩,
      kept, ptr, size, span, args⟩
  rw [if_pos ((overflowTest positive).mpr good)] at test
  unfold width at good
  simp only [if_neg good]
  exact ⟨_, u, a, after, kept, done.then_tail image (by decide) test⟩

end ReductionWrite

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
