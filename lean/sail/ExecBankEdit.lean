import ExecBankEditReadFront
import ExecBankEditReadReplace
import ExecBankEditReturn

/-! Linked instruction contracts for the two indexed slot writes. -/
namespace RegScript.RV64.SailProof.BankOp

structure EditCode (code : List Insn) (start entry store : Nat) : Prop where
  read : EditReadCode code start entry
  resident : ResidentCode code start
  cell : ReadCellCode code entry
  replaceFee : EditFeeCode code start (start+343) 19 14
  frontFee : EditFeeCode code start (start+401) 10 12
  replace : ReplaceCode code start store
  front : FrontCode code start store
  storeCode : BankStore.Code code store
  finish : EditReturnCode code start

theorem EditCode.fee {code : List Insn} {start entry store : Nat} (front : Bool)
    (linked : EditCode code start entry store) :
    EditFeeCode code start (feePC start front) (feeMachine front) (feeLength front) := by
  cases front
  · exact linked.replaceFee
  exact linked.frontFee

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
