import WalkExecEffectCall
import ExecPolicyRun

/-! Keep the execution state across an operand read in the
  policy frame. The walk spills live just above this frame. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count first len : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {l : Site} {live peak : RoutineDepth.Frames}
variable {w t r u : Registers} {a : RAM} {kind : UInt8} {bs : List UInt8}
  {policy take fuel : Nat}
variable {origin : Nat}

/-- Extra stack below the caller's existing 288 mapped bytes. -/
structure PolicySpace (domain : Nat → Prop) (v : Registers) (origin size addr n : Nat) : Prop where
  room : 736 ≤ v 2
  mapped : Mapped domain 448 (v 2-736)
  wire : origin+size ≤ v 2-736 ∨ v 2+22576 ≤ origin
  rom : addr+n ≤ v 2-736 ∨ v 2+22576 ≤ addr

theorem EffectCall.stack (call : EffectCall v t start kind)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v origin program.length addr bytes.length) :
    PolicyOp.Stack domain t (start+430) := by
  have := call.sp
  have := space.room
  refine ⟨call.fits, call.link, by omega, ?_⟩
  intro k lo hi
  unfold PolicyOp.base at lo hi
  by_cases low : k < v 2-288
  · exact space.mapped k (by omega) (by omega)
  exact entry.stack k (by omega) (by omega)

/-- A policy read may use its stack and advance the position
    word. Neither the rest of the reader nor the driver changes. -/
def PolicyRead (v : Registers) (a m : RAM) :=
  ∀ k, (k < v 2-736 ∨ v 2-112 ≤ k) → (k < v 2+10104 ∨ v 2+10112 ≤ k) → a k = m k

theorem PolicyRead.spills (same : PolicyRead v a m) : WalkSpills v a m :=
  fun k h => same k (by omega) (by omega)

theorem PolicyRead.field (same : PolicyRead v a m) (entry : DequeCaller domain v caller pc)
    (k : Nat) (lo : v 10 ≤ k) : a k = m k := by
  have := entry.high
  have := entry.top
  have := entry.machine
  exact same k (by omega) (by omega)

theorem PolicyRead.executed (same : PolicyRead v a m) (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v origin program.length addr bytes.length)
    (state : ExecutionState domain v m origin program count addr bytes work calls cur fs)
    (pos : readLE a 8 (v 2+10104) = (cur.afterId program).pos) :
    ExecutionState domain v a origin program count addr bytes work calls (cur.afterId program) fs := by
  have wire := space.wire
  have rom := space.rom
  have data := state.driver.data
  have keep := same.field entry
  have input : DriverData domain v a origin program count := by
    refine ⟨data.bytes.keep ?_, (read_same _ _ ?_).trans data.programBase,
      (read_same _ _ ?_).trans data.pool, data.directory.fits, data.directory.small,
      (read_same _ _ ?_).trans data.directory.size, data.directory.mapped⟩
    · exact fun k lo hi => same k (by omega) (by omega)
    · exact fun k lo hi => keep k (by omega)
    · exact fun k lo hi => keep k (by omega)
    unfold poolBase
    exact fun k lo hi => same k (by omega) (by omega)
  have returns : ReturnStack v a fs := by
    apply state.driver.stack.keep
    · exact fun k lo hi => same k (by omega) (by omega)
    unfold returnBase
    exact fun k lo hi => same k (by omega) (by omega)
  have length : (cur.rest program).length = cur.len-cur.pos :=
    CSource.Reader.unread_length (data.source state.driver.bounds).live
  refine ⟨⟨input, returns, ⟨(read_same _ _ ?_).trans state.driver.current.pointer,
    (read_same _ _ ?_).trans state.driver.current.length, pos⟩,
    (read_same _ _ ?_).trans state.driver.depth, ?_, state.driver.valid⟩,
    state.budget.keep (fun k lo _ => keep k lo), state.rom.keep ?_, state.outside⟩
  · exact fun k lo hi => same k (by omega) (by omega)
  · exact fun k lo hi => same k (by omega) (by omega)
  · exact fun k lo hi => same k (by omega) (by omega)
  · obtain ⟨cursor, stop⟩ := state.driver.bounds
    exact ⟨by simp only [Suspended.afterId, length]; omega, stop⟩
  exact fun k lo hi => same k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
