import ExecPolicyPairRun
import ExecPolicyTruth

/-! The first-byte shortcut, OR loops and short-circuit destinations in the linked handler. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

structure RightCode (code : List Insn) (policy start loop jumps : Nat) : Prop where
  size : ∀ op w, runSegment code op 2 start w =
    .read 8 (op.plus (w 2) 584) fun n =>
      let t := put w 12 n
      if n = 0 then .tail (address (policy+1039)) t else .tail (address (start+2)) t
  first : ∀ op w, runSegment code op 3 (start+2) w =
    .read 8 (op.plus (w 2) 576) fun p =>
    .read 1 (op.plus p 0) fun b =>
      let t := put (put w 10 p) 11 b
      if b = 0 then .tail (address loop) t else .tail (address (policy+578)) t
  init : ∀ op w, runSegment code op 1 loop w =
    .tail (address (loop+1)) (put w 12 (op.plus (w 10) (w 12)))
  scan : ScanCode code (loop+1) 11 13 12
  finish : ∀ op w, runSegment code op (jumps+1) (loop+5) w =
    .tail (address (policy+1039)) (put w 12 (op.ltU 0 (w 11)))

structure ShortCircuit (code : List Insn) (policy : Nat) : Prop where
  andEmpty : ∀ w, runSegment code rv 1 (policy+126) w =
    if w 11 = 0 then .tail (address (policy+741)) w else .tail (address (policy+127)) w
  andFirst : ∀ op w, runSegment code op 2 (policy+127) w =
    .read 1 (op.plus (w 10) 0) fun x =>
      let t := put w 12 x
      if x ≠ 0 then .tail (address (policy+135)) t else .tail (address (policy+129)) t
  andStart : ∀ op w, runSegment code op 1 (policy+129) w =
    .tail (address (policy+130)) (put w 11 (op.plus (w 10) (w 11)))
  andLoop : ScanCode code (policy+130) 12 13 11
  andTest : ∀ w, runSegment code rv 1 (policy+134) w =
    if w 12 = 0 then .tail (address (policy+1039)) w else .tail (address (policy+135)) w
  andRight : RightCode code policy (policy+135) (policy+140) 1
  orEmpty : ∀ w, runSegment code rv 1 (policy+563) w =
    if w 11 = 0 then .tail (address (policy+573)) w else .tail (address (policy+564)) w
  orFirst : ∀ op w, runSegment code op 3 (policy+564) w =
    .read 1 (op.plus (w 10) 0) fun x =>
      let t := put (put w 13 x) 12 (op.plus 0 1)
      if x ≠ 0 then .tail (address (policy+1039)) t else .tail (address (policy+567)) t
  orStart : ∀ op w, runSegment code op 1 (policy+567) w =
    .tail (address (policy+568)) (put w 11 (op.plus (w 10) (w 11)))
  orLoop : ScanCode code (policy+568) 13 14 11
  orTest : ∀ w, runSegment code rv 1 (policy+572) w =
    if w 13 ≠ 0 then .tail (address (policy+1039)) w else .tail (address (policy+573)) w
  orRight : RightCode code policy (policy+573) (policy+1033) 0
  one : ∀ op w, runSegment code op 2 (policy+578) w =
    .tail (address (policy+1039)) (put w 12 (op.plus 0 1))
  zero : ∀ op w, runSegment code op 2 (policy+741) w =
    .tail (address (policy+1039)) (put w 12 (op.plus 0 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
