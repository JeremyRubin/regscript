import WalkExecInstruction

/-! Route each of the three call headers from the funded dispatch
  through the linked range test to batch_visit. Retain both caller
  frames for the two epilogues on the way back. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {cur f : Suspended} {fs gs : List Suspended} {l : Site}
  {b : UInt8} {bs : List UInt8} {calls : UInt32} {live : RoutineDepth.Frames}

structure WalkCaller (domain : Nat → Prop) (v w t caller : Registers)
    (pc : Nat) (m : RAM) (site owner : Nat) : Prop where
  args : TableArgs domain v w
  call : ExecCall v w site owner
  outer : DequeFrame domain v w caller pc m
  inner : Frame domain w (site+214) t m

structure DirectCall (v w : Registers) (start : Nat) (b : UInt8) : Prop extends Visitor v w where
  fits : ∀ i, w i < 2^64
  sp : w 2+80 = v 2
  link : w 1 = address (start+367)
  byte : w 12 = b.toNat
  more : w 14 = 0

def IsCall (b : UInt8) := b = 0x5c ∨ b = 0x5d ∨ b = 0x5e

private theorem shuffle (op : Alu) (t : Registers) (start : Nat) :
    let r := put (args op (range op t)) 1 (address (start+367))
    r 2 = t 2 ∧ r 10 = op.plus (t 18) 0 ∧ r 11 = op.plus (t 12) 0 ∧
      r 12 = op.plus (t 15) 0 ∧ r 13 = op.plus (t 11) 0 ∧ r 14 = op.plus 0 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Instruction.direct
    (step : Instruction text domain s v w caller pc m site start owner program count addr bytes
      work calls cur fs b bs)
    (code : Layout text start l) (kind : IsCall b) :
    ∃ t fuel, WalkCaller domain v w t caller pc m site owner ∧
      DirectCall v (callee start t) start b ∧
      Link.AtPC text domain s fuel (l.start-36) (callee start t) m := by
  have offset : WalkBatch.offset (poolBase v) b = 226 := by
    rw [WalkBatch.offset, if_neg (not_or.mpr ⟨by unfold poolBase; omega, by
      rcases kind with rfl|rfl|rfl <;> decide⟩)]
    rcases kind with rfl|rfl|rfl <;> decide
  obtain ⟨fuel, t, stable, frame, hit⟩ := step.hit
  rw [offset] at hit
  have hdr : t 15 = b.toNat := stable 15 (by decide) (by decide) (by decide) (by decide)
  have skip : t 15 ≠ rv.plus 0 83 := by rw [hdr]; rcases kind with rfl|rfl|rfl <;> decide
  have group := code.dispatch.group rv t
  dsimp only at group
  rw [if_pos skip] at group
  have jump := hit.then_tail code.image (by decide) group
  let u := put t 10 (rv.plus 0 83)
  have held : Restores t u := by
    intro i _ quiet
    exact if_neg (show i ≠ 10 by rintro rfl; contradiction)
  have inner := frame.keep held (a := m) (fun _ _ _ => rfl)
  have byte : u 15 = b.toNat := hdr
  have enter := code.branch.call code.image jump byte kind
  refine ⟨u, _, ⟨step.args, step.call, step.frame, inner⟩, ?_, enter⟩
  have machine : u 18 = w 10 := stable 18 (by decide) (by decide) (by decide) (by decide)
  have reader : u 12 = w 12 := stable 12 (by decide) (by decide) (by decide) (by decide)
  have mode : u 11 = w 11 := stable 11 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨sp, x, y, z, exec, more⟩ := shuffle rv u start
  have top : callee start u 2+80 = v 2 :=
    (congrArg (·+80) sp).trans (inner.top.trans step.args.sp)
  obtain ⟨_, _, ready, _⟩ := enter
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, inner.nested_fits step.args.fits (callee_kept u start) ready,
    top, rfl, ?_, more⟩
  · exact x.trans (by rw [machine, show rv.plus (w 10) 0 = w 10 from
      Nat.mod_eq_of_lt (step.args.fits 10)]; exact step.call.machine)
  · exact y.trans (by rw [reader, show rv.plus (w 12) 0 = w 12 from
      Nat.mod_eq_of_lt (step.args.fits 12)]; exact step.call.reader)
  · exact exec.trans (by rw [mode, step.call.execute]; rfl)
  exact z.trans (by rw [byte]; exact Nat.mod_eq_of_lt (by have := b.toNat_lt; omega))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
