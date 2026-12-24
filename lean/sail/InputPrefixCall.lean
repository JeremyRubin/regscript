import InputPrefixCode
import RegScript.RV.Transfer

/-! The public pooled wrapper always supplies a temporary receipt, even
  if the caller omitted its own output. Only the caller's clear is optional. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure PooledPrefixCode (code : List Insn) (start : Nat) : Prop where
  push : ∀ op w, runSegment code op 5 5 w =
    let f := op.plus (w 2) (2^64-48)
    let t := put (put w 2 f) 8 (op.plus (w 16) 0)
    Spill.save op w f (.tail (address 10) t) [(1,40), (8,32), (9,24)]
  output : ∀ op w, runSegment code op 1 10 w =
    if w 16 = 0 then .tail (address 16) w else .tail (address 11) w
  clear : ∀ op w, runSegment code op 5 11 w =
    clearTrace op (w 8) (.tail (address 16) w)
  balance : ∀ op w, runSegment code op 1 16 w =
    if w 15 = 0 then .tail (address 39) w else .tail (address 17) w
  setup : ∀ op w, runSegment code op 2 17 w =
    .tail (address 19) (put (put w 16 (op.plus (w 2) 4)) 9 (op.plus (w 15) 0))
  call : Replay.callTarget code 19 = some (address start)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
