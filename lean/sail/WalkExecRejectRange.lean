import WalkExecMeteredRange
import WalkExecSourceReads
import WalkExecBranchSource

/-! A bad conditional source ends execution. Include any exhaustion
  along the way and the common cleanup trace. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid stop pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}
open ReleaseBatch
variable {policy take depth cost ticks : Nat} {file : Register → Bytes}
  {banks : List ReleaseMachine.Bank} {answers : Tests}

/-- Describe just the path to the first runtime error. No promises
    are needed about a skipped arm, later visit or unreached suffix. -/
inductive RejectedRange (answers : Tests) :
    List Nat → Nat → List UInt8 → Prop where
  | invalid {ids : List Nat} {depth : Nat} {sel : UInt8} {bs : List UInt8} {x : BranchPrefix} :
      depth < 32 → x.Read bs → answers.branch sel ids.head? = none →
      RejectedRange answers ids depth (0x53::sel::bs)
  | verifyFailed {ids : List Nat} {depth : Nat} {sel : UInt8} {bs : List UInt8} :
      answers.verify sel ids.head? = none →
      RejectedRange answers ids depth (0x52::sel::bs)
  | verifyTail {ids : List Nat} {depth fee : Nat} {sel : UInt8} {bs : List UInt8} :
      answers.verify sel ids.head? = some fee → RejectedRange answers ids depth bs →
      RejectedRange answers ids depth (0x52::sel::bs)
  | pair {ids : List Nat} {depth : Nat} {op arg : UInt8} {bs : List UInt8} :
      IsReserved op → RejectedRange answers ids depth bs →
      RejectedRange answers ids depth (op::arg::bs)
  | arm {ids : List Nat} {depth : Nat} {sel : UInt8} {bs : List UInt8}
      {x : BranchPrefix} {yes : Bool} :
      depth < 32 → x.Read bs → answers.branch sel ids.head? = some yes →
      RejectedRange answers ids (depth+1) (x.arm yes) →
      RejectedRange answers ids depth (0x53::sel::bs)
  | branchTail {ids : List Nat} {depth cost ticks : Nat} {sel : UInt8}
      {bs : List UInt8} {x : BranchPrefix} {yes : Bool} :
      depth < 32 → x.Read bs → answers.branch sel ids.head? = some yes →
      MeteredRange answers ids (depth+1) (x.arm yes) cost ticks →
      RejectedRange answers ids depth x.tail →
      RejectedRange answers ids depth (0x53::sel::bs)
  | emptyLoop {ids : List Nat} {depth : Nat} {bs : List UInt8} {x : Prefix} :
      readLoop bs = some x → x.width.toNat = 0 →
      RejectedRange answers ids depth (0x50::bs)
  | visit {ids : List Nat} {depth bad : Nat} {bs : List UInt8} {x : Prefix}
      {fees dispatches : Nat → Nat} :
      ids.length < 4 → readLoop bs = some x → x.width.toNat ≠ 0 → bad ≤ x.last.toNat →
      (∀ i, i < bad →
        MeteredRange answers (i::ids) depth (x.rest.take x.width.toNat) (fees i) (dispatches i)) →
      RejectedRange answers (bad::ids) depth (x.rest.take x.width.toNat) →
      RejectedRange answers ids depth (0x50::bs)
  | loopTail {ids : List Nat} {depth : Nat} {bs : List UInt8} {x : Prefix}
      {fees dispatches : Nat → Nat} :
      ids.length < 4 → readLoop bs = some x → x.width.toNat ≠ 0 →
      (∀ i, i ≤ x.last.toNat →
        MeteredRange answers (i::ids) depth (x.rest.take x.width.toNat) (fees i) (dispatches i)) →
      RejectedRange answers ids depth (x.rest.drop x.width.toNat) →
      RejectedRange answers ids depth (0x50::bs)

theorem ChargedRun.reject {p : RAM → Work → UInt32 → Prop}
    (first : ChargedRun text domain s v caller pc m site owner work calls cost ticks p)
    (later : ∀ {a u c}, RangeWrites v a m → p a u c →
      ∃ z, ThroughFree text domain s v caller pc z site owner false) :
    ∃ z, ThroughFree text domain s v caller pc z site owner false := by
  unfold ChargedRun at first
  split at first
  · obtain ⟨_, writes, next⟩ := first
    exact later writes next
  exact first

theorem AtRange.invalid
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (entry : DequeCaller domain v caller pc)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (room : ifs frames < 32) (head : cur.rest program = 0x53::sel::bs) (read : x.Read bs)
    (reads : ExactReads text domain v m file banks) (idle : Inactive v m ids)
    (invalid : testSource file banks sel ids.head? = none) :
    ∃ z, ThroughFree text domain s v caller pc z site owner false := by
  have run := before.branch (answer := none) code linked entry deep room head read (by
    intro w a source args call change access
    rw [before.2.ordinal idle]
    obtain ⟨value, resolve, eq⟩ := reads (sel := sel) (ord := ids.head?) change.range args call access
    exact ⟨value, resolve, eq.trans invalid⟩)
  simpa only [ite_self] using run

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
