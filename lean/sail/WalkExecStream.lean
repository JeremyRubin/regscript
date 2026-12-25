import WalkExecStatus

/-! The linked completion path tests equality by XOR and SEQZ.
  A partially consumed stream rejects even when main completed. -/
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

variable {length pos : Nat}

structure StreamCounters (v : Registers) (m : RAM) (length pos : Nat) : Prop where
  size : readLE m 8 (v 10+48) = length
  position : readLE m 8 (v 10+56) = pos

theorem StreamCounters.keep (data : StreamCounters v m length pos)
    (same : ∀ k, v 10+48 ≤ k → k < v 10+64 → a k = m k) :
    StreamCounters v a length pos :=
  ⟨(read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.size,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.position⟩

private theorem streamValue (pos length : Nat) :
    rv.ltU (rv.xor pos length) 1 = (decide (pos = length)).toNat := by
  have zero : pos ^^^ length = 0 ↔ pos = length := by
    constructor
    · intro h
      have eq := congrArg (fun x => x ^^^ length) h
      simpa [Nat.xor_assoc] using eq
    rintro rfl
    exact Nat.xor_self _
  simp only [rv, sltu, Nat.lt_one_iff, zero]
  by_cases eq : pos = length <;> simp [eq]

private theorem streamValues (op : Alu) (w : Registers) (length pos : Nat)
    (frame : DequeFrame domain v w caller pc m) :
    let t := streamRegs op w length pos
    DequeFrame domain v t caller pc m ∧ t 9 = w 9 ∧ t 8 = op.ltU (op.xor pos length) 1 := by
  have kept : Steady w (put (put (put w 10 length) 11 pos) 10 (op.xor pos length)) := by
    intro k _ quiet _ _ _ _ _
    have free : k ≠ 10 ∧ k ≠ 11 := by simp [volatile] at quiet; omega
    simp only [put, free, ↓reduceIte]
  exact ⟨(frame.steady kept).resultReg _, rfl, rfl⟩

theorem AtStatus.complete (out : AtStatus text domain s v caller pc m site owner 1)
    (code : ExecExit (loadLinked text 0) site) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc) (data : StreamCounters v m length pos) :
    Cleanup text domain s v caller pc m site owner (decide (pos = length)) := by
  obtain ⟨fuel, w, step, args, frame, ptr⟩ := out.final code image (by decide)
  rw [if_neg (by simp)] at step
  obtain ⟨kept, own, result⟩ := streamValues rv w length pos frame
  have := entry.room
  have := entry.machine
  refine ⟨fuel+5, _, ?_, kept, own.trans ptr, ptr ▸ args.fits 9, result.trans (streamValue _ _)⟩
  apply step.then_segment image (by decide)
  rw [code.stream, args.machine,
    show rv.plus (v 10) 48 = v 10+48 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 56 = v 10+56 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => entry.mapped k (by omega) (by omega)) data.size ?_
  exact Link.Reaches.load (fun k lo hi => entry.mapped k (by omega) (by omega))
    data.position (Link.Reaches.tail _ _ _ _)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
