import RegScript.Nano.Bank.Arena
import RegScript.Nano.Bank.Slices
import RegScript.Nano.Curve.Rounds
import RegScript.Nano.Encoding.Wire
import RegScript.Nano.Encoding.Packing
import RegScript.Nano.Values.Fields
import RegScript.Nano.Circuit.Registers
import RegScript.Nano.Arithmetic.Dispatch
import RegScript.Nano.Encoding.ByteALU
import RegScript.SpecializeService
import RegScript.Nano.Bank
import RegScript.ReleaseInterpreter

namespace RegScript.NanoBase.Bank
open ReleaseMachine
def getBank (id : Nat) : Op ReleaseMachine.Bank := fun s => do
  return (← BankArena.read s.banks id, s)

theorem getBank_eq : getBank = ReleaseMachine.bank := by
  funext id s
  simp [getBank, ReleaseMachine.bank, BankArena.read_eq]

def putBank (id : Nat) (b : ReleaseMachine.Bank) : Op Unit := modify fun s =>
  {s with banks := (BankArena.write s.banks id b).getD s.banks}

theorem putBank_eq : putBank = ReleaseMachine.setBank := by
  funext id b s
  change some ((), {s with banks := (BankArena.write s.banks id b).getD s.banks}) =
    some ((), {s with banks := s.banks.set id b})
  rw [BankArena.write_eq]
  by_cases ok : id < s.banks.length
  · simp [ok]
  · simp [ok, List.set_eq_of_length_le (Nat.le_of_not_gt ok)]

specialize_service count from ReleaseMachine.bankCount using getBank_eq, BankProgram.count_eq
specialize_service peekService from ReleaseMachine.peek using BankProgram.peek_eq, getBank_eq
specialize_service pushService from ReleaseMachine.push using BankProgram.push_eq, getBank_eq, putBank_eq
specialize_service popService from ReleaseMachine.pop using BankProgram.pop_eq, getBank_eq, putBank_eq
specialize_service readBank from ReleaseMachine.readBank using peekService_eq, Registers.debit_eq
specialize_service source from ReleaseMachine.source using peekService_eq, getBank_eq, Registers.readState_eq
def write (dst : Nat) (v : Bytes) : Op Unit := do
  if dst = 15 then pushService 0 false v
  else
    if reg : dst < 15 then
      guard (!Arithmetic.lt 520 v.length)
      modify fun s => Registers.store s ⟨dst,reg⟩ v
    else failure

theorem write_eq : write = ReleaseMachine.write := by
  funext dst v
  by_cases stack : dst = 15
  · simp [write, ReleaseMachine.write, stack, pushService_eq]
  · by_cases reg : dst < 15
    · simp [write, ReleaseMachine.write, stack, reg, Registers.store_eq,
        show (¬520 < v.length) ↔ v.length ≤ 520 by omega]
    · simp [write, ReleaseMachine.write, stack, reg, guard, failure]; rfl
specialize_service bankAge from ReleaseMachine.bankAge using source_eq
specialize_service resolveAge from ReleaseMachine.resolveAge using bankAge_eq
specialize_service replaceService from ReleaseMachine.replace using getBank_eq, putBank_eq
specialize_service frontService from ReleaseMachine.pushFront using getBank_eq, putBank_eq
specialize_service bankOp from ReleaseMachine.bankOp using frontService_eq, replaceService_eq, resolveAge_eq, count_eq, readBank_eq, write_eq, source_eq, pushService_eq, popService_eq, Registers.debit_eq

specialize_service appendSegment from ReleaseMachine.appendSegment using source_eq, getBank_eq, putBank_eq, BankProgram.take_eq, BankProgram.drop_eq
specialize_service segmentList from ReleaseMachine.segmentList using appendSegment_eq, Registers.debit_eq
specialize_service segments from ReleaseMachine.segments using segmentList_eq
specialize_service takeCode from ReleaseMachine.takeCode using Framing.span_eq
specialize_service takeStream from ReleaseMachine.takeStream using Framing.span_eq
specialize_service compactCode from ReleaseMachine.compactCode using Compact.read_eq
specialize_service compactStream from ReleaseMachine.compactStream using Compact.read_eq
specialize_service hashCount from ReleaseMachine.hashCount using Arithmetic.add_eq

private def fetchCode (_ : Bool) := takeCode
private theorem fetchCode_eq : fetchCode = CSource.ReleaseEffects.takeCode := by
  funext c n
  rw [fetchCode, CSource.ReleaseEffects.takeCode_eq, takeCode_eq]

private def readCompactCode (_ : Bool) := compactCode
private theorem readCompactCode_eq : readCompactCode = CSource.ReleaseEffects.compactCode := by
  funext c
  rw [readCompactCode, CSource.ReleaseEffects.compactCode_eq, compactCode_eq]

specialize_service effects from ReleaseMachine.effects using source_eq, write_eq, Registers.debit_eq, takeStream_eq, compactStream_eq

def choose (_ : Bool) := effects
theorem choose_eq : choose = CSource.ReleaseEffects.choose := by
  funext fromC ord
  rw [CSource.ReleaseEffects.choose_eq, choose, effects_eq]

def chooseSegmentList (_ : Bool) := segmentList
theorem chooseSegmentList_eq : chooseSegmentList = CSource.ReleaseEffects.segmentList := by
  funext fromC ord n
  rw [CSource.ReleaseEffects.segmentList_eq, chooseSegmentList, segmentList_eq]

def chooseSegments (_ : Bool) := segments
theorem chooseSegments_eq : chooseSegments = CSource.ReleaseEffects.segments := by
  funext fromC ord
  rw [CSource.ReleaseEffects.segments_eq, chooseSegments, segments_eq]

private theorem equalService (a b : Bytes) : bytesEq a b = (a == b) := by rw [bytesEq_eq]
private theorem arithService (fromC : Bool) (ord : Option Nat) :
    ArithmeticCall.arithmetic ord = ReleaseWords.arithmetic (choose fromC ord) := by
  rw [ArithmeticCall.arithmetic_eq,choose_eq,CSource.ReleaseEffects.choose_eq]

private theorem cArithService (fromC : Bool) (ord : Option Nat) (op : UInt8) (dst : Nat) :
    ArithmeticCall.arithmetic ord op dst = CSource.ReleaseArithmetic.execute (choose fromC ord) op dst := by
  rw [CSource.ReleaseArithmetic.execute_eq,arithService]

private def operand (fromC : Bool) (ord : Option Nat) :=
  ReleaseWords.operand (choose fromC ord)

private theorem operand_eq : operand = CSource.ReleaseEffects.operand := by
  funext fromC ord
  rw [operand, choose_eq, CSource.ReleaseEffects.choose_eq, CSource.ReleaseEffects.operand_eq]

specialize_service opInput from ReleaseMachine.input using operand_eq
specialize_service opCurve from ReleaseMachine.curve using choose_eq, Registers.debit_eq, fetchCode_eq, readCompactCode_eq
specialize_service opFinishSignature from ReleaseMachine.finishSignature using write_eq, Registers.debit_eq
specialize_service opSignature from ReleaseMachine.signature using opFinishSignature_eq
specialize_service opVerifySchnorr from ReleaseMachine.verifySchnorr using opInput_eq, opSignature_eq
specialize_service byteOperation from ReleaseMachine.bytesOp using opInput_eq, choose_eq, ByteALU.evaluate_eq, Registers.debit_eq

def opBytesOp (_ : Bool) := byteOperation false
theorem opBytesOp_eq : opBytesOp = ReleaseMachine.bytesOp := by
  funext fromC ords dst k
  cases fromC
  · rw [opBytesOp,byteOperation_eq]
  · rw [opBytesOp,byteOperation_eq,ReleaseMachine.bytesOp_eq]
specialize_service opHash256 from ReleaseMachine.hash256 using opInput_eq, choose_eq, Registers.debit_eq, hashCount_eq
private theorem boundaryService : @Packing.boundary State = @ReleaseWords.boundary State := by rw [Packing.boundary_eq]
specialize_service opRunArm from ReleaseMachine.runArm using opInput_eq, opCurve_eq, opVerifySchnorr_eq, opHash256_eq, opBytesOp_eq, choose_eq, arithService, cArithService, Opcode.truth_eq, equalService, ValueNumber.operand_eq, Registers.debit_eq, boundaryService, Packing.timelock_eq, fetchCode_eq, readCompactCode_eq
specialize_service opSlice from ReleaseMachine.slice using choose_eq, Fields.slice_eq, Registers.debit_eq, fetchCode_eq
specialize_service opPolicy from ReleaseMachine.policy using opRunArm_eq, opSlice_eq, effects_eq
specialize_service opReadValue from ReleaseMachine.readValue using operand_eq
specialize_service opDigits from ReleaseMachine.digits using choose_eq, Fields.digits_eq, Registers.debit_eq
specialize_service opJoinBits from ReleaseMachine.joinBits using opReadValue_eq, choose_eq, Fields.join_eq
specialize_service opReduce from ReleaseMachine.reduceBytes using choose_eq, Fields.reduction_eq
specialize_service opVerifyEqual from ReleaseMachine.verifyEqual using choose_eq, equalService, Registers.debit_eq, fetchCode_eq
specialize_service opSigHash from ReleaseMachine.sigHash using choose_eq, Registers.debit_eq
specialize_service opHashVector from ReleaseMachine.hashVector using choose_eq, chooseSegmentList_eq, Registers.debit_eq, hashCount_eq
specialize_service opChain from ReleaseMachine.chain using opReadValue_eq, choose_eq, chooseSegments_eq, Registers.debit_eq, hashCount_eq, Rounds.chain_eq
specialize_service opPath from ReleaseMachine.path using opReadValue_eq, choose_eq, Registers.debit_eq, hashCount_eq, Rounds.path_eq
specialize_service opBaseTarget from ReleaseMachine.baseTarget using opSlice_eq, opDigits_eq, opJoinBits_eq, opReduce_eq, opVerifyEqual_eq, opSigHash_eq, opHashVector_eq, opChain_eq, opPath_eq, choose_eq, chooseSegments_eq, Registers.debit_eq
specialize_service opSpecialString from ReleaseMachine.specialString using choose_eq, readCompactCode_eq, Registers.debit_eq
specialize_service opConstant from ReleaseMachine.constant using opSpecialString_eq, opRunArm_eq
specialize_service opExecute from ReleaseMachine.execute using opPolicy_eq, opBaseTarget_eq, opConstant_eq, opRunArm_eq
specialize_service opOrdinary from ReleaseMachine.ordinary using opExecute_eq
specialize_service interpreterEffects from ReleaseInterpreter.effects using source_eq, write_eq, peekService_eq, opOrdinary_eq, bankOp_eq, Registers.debit_eq, Arithmetic.add_eq

end RegScript.NanoBase.Bank
