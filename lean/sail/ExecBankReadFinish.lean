import ExecBankReadCharge

/-! Recover the staged pointer and length after the debit. The same
  immutable bytes are passed to the linked register writer. -/
namespace RegScript.RV64.SailProof.BankOp.Read

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge SourceOp

variable {text : List Nat} {domain : Nat → Prop} {m a z : RAM} {s : Cpu}
  {v w t u : Registers} {start pc fuel pool id workspace width len p helper writer : Nat}
  {row first fwd capacity count age arena lengths i j : Nat} {d : ReleaseDirectory.Bank}
  {work : Work} {bank : ReleaseMachine.Bank} {xs : Bytes}

theorem Code.finish (code : Code (loadLinked text 0) start helper)
    (layout : Layout (loadLinked text 0) start) (write : WriteCode (loadLinked text 0) start writer)
    (image : Link.Image text) (found : Found text domain s v pc start helper m p xs.length)
    (data : PolicyOp.VerifyMachine domain v m work) (fits : xs.length ≤ 520)
    (value : Borrow domain m p xs) (away : p+xs.length ≤ base v+16 ∨ base v+16+16 ≤ p)
    (clear : MeterClear (v 10) p xs.length) :
    let a := span v m p xs.length
    if VM.units xs.length ≤ work.remaining.toNat then
      ∃ u, Write text domain s v u pc writer start (receipt v a (bodyCost work (VM.units xs.length))) p xs
    else PolicyOp.Answer text domain s v pc a false := by
  intro a
  obtain ⟨steps, _, live, ptr, size, hit⟩ := found
  obtain ⟨t, frame, left, price, check⟩ := code.stage image hit live ptr size data fits
  have := live.stack.top
  have := live.stack.fits 2
  have := data.above
  have := value.room
  split
  · rename_i enough
    rw [if_pos enough] at check
    have machine : PolicyOp.VerifyMachine domain v a work :=
      data.keep fun i lo _ => span.keep (by omega)
    obtain ⟨u, active, reg, saved, atReturn⟩ :=
      code.debit image check frame machine left price enough
    let z := receipt v a (bodyCost work (VM.units xs.length))
    have savedBytes (i : Nat) (lo : base v+16 ≤ i) (hi : i < base v+32) :
        z i = a i := receipt_outside _ _ _ _ (by omega)
    obtain ⟨stored, count⟩ := span.fields (v := v) (m := m) (p := p)
      (len := xs.length) (by omega) (by omega)
    have pz : readLE z 8 (base v+16) = p :=
      (read_same (mem := z) (other := a) 8 (base v+16) (fun i lo hi => savedBytes i lo (by omega))).trans stored
    have nz : readLE z 8 (base v+24) = xs.length :=
      (read_same (mem := z) (other := a) 8 (base v+24) (fun i lo hi => savedBytes i (by omega) (by omega))).trans count
    let r := put (put (put (put u 12 p) 13 xs.length) 10 (v 10)) 11 (v 13)
    have ready : Link.AtPC text domain s (steps+6+7+1+5) (start+228) r z := by
      apply atReturn.then_segment image (k := 5) (by decide)
      rw [code.write, active.sp, saved, reg,
        show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
        show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega),
        show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (live.stack.fits 10),
        show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (live.stack.fits 13)]
      exact Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) pz
        (.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) nz (.tail _ _ _ _))
    refine write.prepare image ready ?frame rfl rfl rfl rfl ?data
    case data =>
      apply value.keep
      intro i lo hi
      exact (receipt_outside _ _ _ _ (by unfold MeterClear at clear; omega)).trans (span.keep (by omega))
    unfold r
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active
  rename_i short
  rw [if_neg short] at check
  exact code.reject layout image check frame

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Read
