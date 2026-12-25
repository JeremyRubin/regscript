import ExecBankAgeCode
import BatchWord

/-! The 0xff arm calls rs_uleb32 and zero-extends its temporary. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def wordArgs (alu : Alu) (w : Registers) :=
  let t := put (put w 18 (alu.plus (w 13) 0)) 20 (alu.plus (w 10) 0)
  put (put t 10 (alu.plus (w 11) 0)) 11 (alu.plus (w 2) 16)

def resume (alu : Alu) (w : Registers) :=
  put (put w 10 (alu.plus (w 20) 0)) 13 (alu.plus (w 18) 0)

structure WordCode (code : List Insn) (start word : Nat) : Prop where
  prepare : ∀ alu w, runSegment code alu 4 (start+317) w =
    .tail (address (start+321)) (wordArgs alu w)
  call : Replay.callTarget code (start+321) = some (address word)
  status : ∀ w, runSegment code rv 1 (start+323) w =
    if w 10 = 0 then .tail (address (start+53)) w else .tail (address (start+324)) w
  finish : ∀ alu w, runSegment code alu 4 (start+324) w =
    .read 4 (alu.plus (w 2) 16) fun n =>
    .write 8 (alu.plus (w 2) 8) n <|
      .tail (address (start+328)) (resume alu (put w 10 n))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
