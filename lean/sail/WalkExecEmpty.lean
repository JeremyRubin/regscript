import WalkExecRun

/-! For a zero-length main range the first rs_walk_step exhausts the
  outermost reader. Recover its caller contract and return to the
  run_deque_main status check with no instruction dispatch. -/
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

theorem ExecCall.empty (call : ExecCall v w site owner) (args : TableArgs domain v w)
    (entry : DequeCaller domain v caller pc)
    (fits : p < 2^64) (away : p ≤ v 2-4016 ∨ v 2+22576 ≤ p) :
    Caller domain w (site+216) p 0 ∧
    OperandReader (w 12) p 0 (execRAM v m p 0) [] ∧ Outermost domain w (execRAM v m p 0) := by
  have := entry.top
  have := entry.low
  have := entry.fits 2
  have := args.sp
  have := call.reader
  refine ⟨⟨args.fits, call.link, by omega, fun k lo hi => entry.stack k (by omega) (by omega),
    fun k lo hi => entry.stack k (by omega) (by omega), fun k lo hi => by omega, by omega,
    by omega⟩, ⟨by omega, by omega, by omega, Nat.le_refl _, ?_, ?_, ?_, ?_⟩,
    ⟨by omega, fun k lo hi => entry.stack k (by omega) (by omega), .inr (by omega), ?_⟩⟩
  · rw [call.reader, execRAM, initReader, show execView v 12 = v 2+10088 from rfl]
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits
  · rw [call.reader, execRAM, initReader, show execView v 12 = v 2+10088 from rfl,
      read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  · rw [call.reader, execRAM, initReader, show execView v 12 = v 2+10088 from rfl]
    exact read_store _ _ _ _ (by decide)
  · intro i b found; simp at found
  rw [call.reader, execRAM, initReader, show execView v 12 = v 2+10088 from rfl]
  iterate 5 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ (by decide)

def AtStatus (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v caller : Registers)
    (pc : Nat) (m : RAM) (site owner status : Nat) :=
  ∃ fuel t, Link.AtPC text domain s fuel (site+216) t m ∧ TableArgs domain v t ∧
    DequeFrame domain v t caller pc m ∧ ExecRegs v t owner ∧ t 10 = status

theorem FirstExec.empty
    (first : FirstExec text domain s v caller pc (execRAM v m p 0) site start owner)
    (code : EndCode (loadLinked text 0) start) (image : Link.Image text)
    (push : Entry (loadLinked text 0) start)
    (pop : Link.Epilogue (loadLinked text 0) (start+170) 112 WalkBatch.slots)
    (entry : DequeCaller domain v caller pc)
    (fits : p < 2^64) (away : p ≤ v 2-4016 ∨ v 2+22576 ≤ p) :
    ∃ a, LocalWrites v a (execRAM v m p 0) ∧ AtStatus text domain s v caller pc a site owner 1 := by
  obtain ⟨fuel,w,⟨_, steps, ready, ram⟩, args, frame, call⟩ := first
  obtain ⟨abi, reader, outer⟩ := call.empty (m := m) args entry fits away
  obtain ⟨t, same, result, _, run, hit, mem⟩ := code.finish image push pop ready ram abi reader outer
  have next : Link.AtPC text domain s (fuel+24) (site+216) t (saved w (execRAM v m p 0)) :=
    ⟨_, steps.append run, hit, mem⟩
  have held : Restores w t := fun i _ free => same i free
  have writes : LocalWrites v (saved w (execRAM v m p 0)) (execRAM v m p 0) := by
    intro k out
    apply Spill.untouched_byte
    intro x present
    have bounds := spills x present
    have := entry.low
    have := args.sp
    unfold base
    omega
  exact ⟨_, writes, _, _, next, args.restored held next,
    (frame.steady (.ofRestores held)).keepSpills (fun k lo _ => writes k (by omega)),
    call.toExecRegs.after held, result⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
