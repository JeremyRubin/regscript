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
      if n = 0 then .tail (address (policy+1022)) t else .tail (address (start+2)) t
  first : ∀ op w, runSegment code op 3 (start+2) w =
    .read 8 (op.plus (w 2) 576) fun p =>
    .read 1 (op.plus p 0) fun b =>
      let t := put (put w 10 p) 11 b
      if b = 0 then .tail (address loop) t else .tail (address (policy+596)) t
  init : ∀ op w, runSegment code op 1 loop w =
    .tail (address (loop+1)) (put w 12 (op.plus (w 10) (w 12)))
  scan : ScanCode code (loop+1) 11 13 12
  finish : ∀ op w, runSegment code op (jumps+1) (loop+5) w =
    .tail (address (policy+1022)) (put w 12 (op.ltU 0 (w 11)))

structure ShortCircuit (code : List Insn) (policy : Nat) : Prop where
  andEmpty : ∀ w, runSegment code rv 1 (policy+122) w =
    if w 11 = 0 then .tail (address (policy+732)) w else .tail (address (policy+123)) w
  andFirst : ∀ op w, runSegment code op 2 (policy+123) w =
    .read 1 (op.plus (w 10) 0) fun x =>
      let t := put w 12 x
      if x ≠ 0 then .tail (address (policy+131)) t else .tail (address (policy+125)) t
  andStart : ∀ op w, runSegment code op 1 (policy+125) w =
    .tail (address (policy+126)) (put w 11 (op.plus (w 10) (w 11)))
  andLoop : ScanCode code (policy+126) 12 13 11
  andTest : ∀ w, runSegment code rv 1 (policy+130) w =
    if w 12 = 0 then .tail (address (policy+1022)) w else .tail (address (policy+131)) w
  andRight : RightCode code policy (policy+131) (policy+136) 1
  orEmpty : ∀ w, runSegment code rv 1 (policy+581) w =
    if w 11 = 0 then .tail (address (policy+591)) w else .tail (address (policy+582)) w
  orFirst : ∀ op w, runSegment code op 3 (policy+582) w =
    .read 1 (op.plus (w 10) 0) fun x =>
      let t := put (put w 13 x) 12 (op.plus 0 1)
      if x ≠ 0 then .tail (address (policy+1022)) t else .tail (address (policy+585)) t
  orStart : ∀ op w, runSegment code op 1 (policy+585) w =
    .tail (address (policy+586)) (put w 11 (op.plus (w 10) (w 11)))
  orLoop : ScanCode code (policy+586) 13 14 11
  orTest : ∀ w, runSegment code rv 1 (policy+590) w =
    if w 13 ≠ 0 then .tail (address (policy+1022)) w else .tail (address (policy+591)) w
  orRight : RightCode code policy (policy+591) (policy+1016) 0
  one : ∀ op w, runSegment code op 2 (policy+596) w =
    .tail (address (policy+1022)) (put w 12 (op.plus 0 1))
  zero : ∀ op w, runSegment code op 2 (policy+732) w =
    .tail (address (policy+1022)) (put w 12 (op.plus 0 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
