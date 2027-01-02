import ExecTapFrame

/-! Pass the machine, reader and destination from the extension into TAPBRANCH. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def args (op : Alu) (w : Registers) :=
  put (put (put w 10 (op.plus (w 8) 0)) 11 (op.plus (w 18) 0)) 12 (op.plus (w 9) 0)

structure Route (code : List Insn) (ext start : Nat) : Prop where
  setup : ∀ op w, runSegment code op 3 (ext+430) w =
    .tail (address (ext+433)) (args op w)
  call : Replay.callTarget code (ext+433) = some (address start)
  done : ∀ w, runSegment code rv 1 (ext+435) w =
    .tail (address (ext+530)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
