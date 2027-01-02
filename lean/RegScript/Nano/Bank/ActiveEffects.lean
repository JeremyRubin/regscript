import RegScript.Nano.Bank.Effects
import RegScript.Nano.Hashing.Hash
import RegScript.Nano.Hashing.ShaDigest
import RegScript.Nano.Program.ActiveScan
import RegScript.Nano.Transaction.Tx

namespace RegScript.NanoBase.Bank
open ReleaseMachine

specialize_service trimmed from Extensions.Trim.trimmed using
  BankProgram.drop_eq, BankProgram.take_eq, Arithmetic.sub_eq
specialize_service trim from Extensions.Trim.trim using
  trimmed_eq, effects_eq, getBank_eq, putBank_eq

specialize_service txSelect from Extensions.TxGet.select using Auth.le_eq, Auth.prevout_eq
specialize_service txRead from Extensions.TxGet.read using txSelect_eq
specialize_service txGet from Extensions.txGet using
  txRead_eq, effects_eq, write_eq

specialize_service loadPath from Extensions.TapPath.loadPath using
  getBank_eq, putBank_eq, Registers.debit_eq, Arithmetic.mul_eq

def tapParent (x y : Bytes) : Bytes :=
  RegScript.Host.tagged sha256 "TapBranch" (if Auth.bytesLt x y then x ++ y else y ++ x)

theorem tapParent_eq : tapParent = Extensions.TapPath.parent := by
  funext x y
  simp only [tapParent, Extensions.TapPath.parent, sha256_eq, Auth.bytesLt_eq, decide_eq_true_eq]

specialize_service tapBranch from Extensions.TapPath.tapBranch using
  getBank_eq, putBank_eq, Registers.debit_eq, BankProgram.take_eq, BankProgram.drop_eq,
  tapParent_eq, write_eq, Arithmetic.add_eq, Arithmetic.mul_eq

specialize_service chainIndex from ReleaseMachine.withIndex using Fields.unsigned_eq
specialize_service chainStart from Extensions.chainStart using source_eq
specialize_service activeChain from Extensions.chain using
  chainIndex_eq, chainStart_eq, takeStream_eq, source_eq, segments_eq, Registers.debit_eq, Rounds.chain_eq,
  hashCount_eq, write_eq, Arithmetic.sub_eq, Arithmetic.add_eq, Arithmetic.mul_eq

/-- All calls, including those resumed from an arbitrary register, feed
the saved chaining words into the same 768-input compression circuit. -/
def streamBlock := ShaBlock.step

theorem streamBlock_eq : streamBlock = Extensions.StreamingSha.step :=
  funext fun s => funext (ShaBlock.step_eq s)

private def packedBlock (s : Extensions.StreamingSha.Words) (w : Vector UInt32 16) :=
  Sha256Core.block (Hash.blockWords words) s w.toArray

@[csimp] private theorem streamBlock_packed : streamBlock = packedBlock := by
  funext s w
  rw [streamBlock_eq, packedBlock, words_eq]

specialize_service streamLittle from VM.littleEndian using Arithmetic.add_eq, Arithmetic.mul_eq
specialize_service streamUnpack from Extensions.StreamingSha.unpack using streamLittle_eq
specialize_service streamDecode from Extensions.StreamingSha.decode using streamUnpack_eq
specialize_service streamConsume from Extensions.StreamingSha.consume using streamBlock_eq
specialize_service streamExtend from Extensions.StreamingSha.extend using
  streamConsume_eq, Arithmetic.add_eq
specialize_service streamEncode from Extensions.StreamingSha.encode using Auth.le_eq
specialize_service streamStateOf from Extensions.StreamingSha.stateOf using streamConsume_eq
specialize_service baseTags from ReleaseMachine.specialStrings using sha256_eq
specialize_service initialStates from Extensions.initialStates using
  baseTags_eq, streamStateOf_eq, streamEncode_eq
specialize_service streamDigest from Extensions.StreamingSha.digest using streamConsume_eq
specialize_service streamResult from Extensions.StreamingSha.result using
  streamExtend_eq, streamEncode_eq, streamDigest_eq
specialize_service frameParts from Extensions.StreamingSha.frameParts using Packing.word_eq
specialize_service readParts from Extensions.StreamingSha.readParts using segmentList_eq, frameParts_eq
specialize_service activeJoin from Extensions.StreamingSha.join using
  readParts_eq, Registers.debit_eq, source_eq, write_eq
specialize_service activeStream from Extensions.StreamingSha.stream using
  takeCode_eq, source_eq, streamDecode_eq, readParts_eq, Registers.debit_eq, hashCount_eq, streamResult_eq,
  write_eq, Arithmetic.add_eq

specialize_service activeOp from Extensions.Opcode.perform using
  trim_eq, loadPath_eq, txGet_eq, activeStream_eq, activeJoin_eq, activeChain_eq,
  tapBranch_eq, effects_eq, source_eq, write_eq, initialStates_eq

/-- Extended ordinary frames use the same source, bank, register and
accounting services as the Nano handlers for the remaining families. -/
def activeEffects (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) :
    ReleaseControl.Effects State :=
  let base := interpreterEffects host
  {base with ordinary := fun ords offset h args =>
    match ActiveScan.opcode h args with
    | some op =>
      match op.operands args with
      | some fields => framed (activeOp op ctx host ords.head? (h.toNat % 16)) fields
      | none => fun _ => none
    | none =>
      match Extensions.Packing.operands h args with
      | some (header, operands) => base.ordinary ords offset header operands
      | none => fun _ => none}

theorem activeEffects_eq (ctx : Extensions.TxGet.Context) :
    activeEffects ctx = Extensions.services ctx := by
  funext host
  simp only [activeEffects, interpreterEffects_eq, ActiveScan.opcode_eq, activeOp_eq,
    Extensions.services]
  rfl

end RegScript.NanoBase.Bank
