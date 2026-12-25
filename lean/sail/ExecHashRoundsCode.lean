import ExecHashFrame

/-! The round number fits in one byte. Each iteration rewrites that
  byte and then updates the final descriptor to point at the new state. -/
namespace RegScript.RV64.SailProof.HashOp.Rounds

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

def digestArgs (op : Alu) (w : Registers) (user helper : Nat) :=
  let t := put (put w 10 user) 14 (op.plus (w 2) 0)
  let t := put (put t 11 (op.plus 0 0)) 12 (op.plus (w 20) 0)
  put (put t 13 (op.plus (w 23) 0)) 1 (address (helper+41))

def copyArgs (op : Alu) (w : Registers) :=
  put (put (put w 11 (op.plus (w 2) 0)) 10 (op.plus (w 8) 0)) 12 (op.plus (w 19) 0)

structure LoopCode (code : List Insn) (helper : Nat) : Prop where
  lookup : ∀ op w, runSegment code op 4 (helper+31) w =
    .read 8 (op.plus (w 21) 8) fun table =>
    .write 1 (op.plus (w 25) 0) (op.byte (w 18)) <|
    .read 8 (op.plus table 40) fun target =>
      let t := put (put w 10 table) 15 target
      if target = 0 then .tail (address (helper+52)) t else .tail (address (helper+35)) t
  digest : ∀ op w, runSegment code op 6 (helper+35) w =
    .read 8 (op.plus (w 10) 0) fun user =>
      dispatch code.length (jalrTarget (w 15) 0) (digestArgs op w user helper)
        (runSegment code op 0)
  check : ∀ w, runSegment code rv 1 (helper+41) w =
    if w 10 = 0 then .tail (address (helper+52)) w else .tail (address (helper+42)) w
  setup : ∀ op w, runSegment code op 3 (helper+42) w =
    .tail (address (helper+45)) (copyArgs op w)
  copy : Replay.callTarget code (helper+45) = some (address 49152)
  step : ∀ op w, runSegment code op 4 (helper+47) w =
    let t := put w 18 (op.addWord (w 18) 1)
    .write 8 (op.plus (w 24) 16) (w 8) <|
    .write 8 (op.plus (w 24) 24) (w 19) <|
      if w 9 ≠ t 18 then .tail (address (helper+31)) t else .tail (address (helper+51)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp.Rounds
