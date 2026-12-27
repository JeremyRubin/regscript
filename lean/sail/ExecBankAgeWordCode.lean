import ExecBankAgeCode
import BatchWord

/-! The 0xff arm calls rs_uleb32 and zero-extends its temporary. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def wordArgs (alu : Alu) (w : Registers) :=
  let t := put (put (put w 20 (alu.plus (w 11) 0)) 21 (alu.plus (w 13) 0)) 22 (alu.plus (w 10) 0)
  put (put t 11 (alu.plus (w 2) 8)) 10 (alu.plus (w 18) 0)

def resume (alu : Alu) (w : Registers) :=
  let t := put (put w 10 (alu.plus (w 22) 0)) 13 (alu.plus (w 21) 0)
  put t 11 (alu.plus (w 20) 0)

structure WordCode (code : List Insn) (start word : Nat) : Prop where
  prepare : ∀ alu w, runSegment code alu 5 (start+400) w =
    .tail (address (start+405)) (wordArgs alu w)
  call : Replay.callTarget code (start+405) = some (address word)
  status : ∀ w, runSegment code rv 1 (start+407) w =
    if w 10 = 0 then .tail (address (start+72)) w else .tail (address (start+408)) w
  finish : ∀ alu w, runSegment code alu 4 (start+408) w =
    .read 4 (alu.plus (w 2) 8) fun n =>
      .tail (address (start+412)) (resume alu (put w 9 n))
  branch : choose code start 412
  back : ∀ w, runSegment code rv 1 (start+413) w = .tail (address (start+248)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
