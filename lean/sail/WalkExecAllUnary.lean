import WalkExecAllUnaryEffects
import WalkExecAllByte
import WalkExecAllSize
import WalkExecAllPackCompact
import WalkExecAllPackCompactWord
import WalkExecAllUnpack

/-! Family D carries either a direct selector nibble or the escape
and its byte. All seven policy operations resume at the physical
instruction boundary, even when the local format byte is unused. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {a z h m : RAM} {lengths storage slots pos cursor : Nat} {b tag sel op fmt : UInt8}
  {work : Work} {calls : UInt32} {args tail rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {byte policy take reader writer cell : Nat} {effects : ReleaseControl.Effects State}
  {defs : List Routine}

theorem BaseHandler.packedUnary {putBool word decode encode : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (unary : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (truth : PolicyOp.Unary.Linked e.text e.bytes e.addr policy sites.operand sites.source putBool)
    (put : PolicyOp.PutBool.Code (loadLinked e.text 0) putBool writer)
    (length : PolicyOp.Size.Linked e.text e.bytes e.addr policy sites.operand sites.source word)
    (putWord : PolicyOp.WriteWord.Code (loadLinked e.text 0) word writer)
    (programLength : readLE e.initial 8 (e.v 10+80) = e.program.length)
    (bytes : PolicyOp.ByteOp.Linked e.text e.bytes e.addr policy sites.operand sites.source)
    (loops : PolicyOp.ByteOp.RunCode (loadLinked e.text 0) policy)
    (out : PolicyOp.ByteOp.WriterCode (loadLinked e.text 0) policy)
    (route : PolicyOp.Words.Route e.text e.bytes e.addr policy)
    (read : PolicyOp.Pack.ReadCode (loadLinked e.text 0) policy sites.operand sites.byte)
    (compact : PolicyOp.Pack.Code (loadLinked e.text 0) policy)
    (unpack : PolicyOp.Unpack.Code (loadLinked e.text 0) policy decode encode word)
    (pack : PolicyOp.Pack.WordCode (loadLinked e.text 0) policy encode)
    (decoder : PolicyOp.Unpack.Decode e.text decode) (encoder : PolicyOp.Unpack.Encode e.text encode)
    (model : UnaryEffects effects) (negate : NotEffects effects) (size : SizeEffects effects e.program.length)
    (byteOps : ByteEffects effects) (conversions : PackEffects effects)
    (write : ValueWriter e lengths storage effects defs writer)
    (step : StepWriter e lengths storage writer)
    (family : b.toNat / 16 = 13) (high : 80 ≤ tag.toNat) (width : Unary.Width tag tail) :
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b (tag::tail) rest := by
  intro st s a z work calls cursor w paid
  rw [model _ _ _ _ _ _ family high width]
  rcases handler.unaryEntry unary family high width paid with ⟨valid,entered⟩ | ⟨bad,failed⟩
  · have ok : ¬ (tag%16 = 15 ∧ tail.headD 0 < 15) := by
      rintro ⟨escape,small⟩
      have := valid escape
      simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at small this
      omega
    rw [if_neg ok]
    have cases := unaryCases high
    generalize Unary.kind tag = op at cases entered ⊢
    generalize Unary.selector tag tail = sel at entered ⊢
    generalize Unary.format tag = fmt at entered ⊢
    have fam := (policyHeader_fields b).1
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact handler.packedNot unary truth put negate write entered paid
    · exact handler.packedSize unary length putWord programLength size write entered paid
    · exact handler.packedBytes (kind := .invert) unary bytes loops out byteOps write rfl entered paid
    · exact handler.packedBytes (kind := .reverse) unary bytes loops out byteOps write rfl entered paid
    · rw [show unaryArgs 44 sel fmt = [44,sel] from rfl,
        conversions.compact _ _ _ _ (dispatchState st) fam paid.data.2.clean]
      simp only [packCompactResult, packWrite, writeValue_header]
      exact handler.packCompact unary route step read compact entered paid
    · rw [show unaryArgs 45 sel fmt = [45,sel,fmt] from rfl,
        conversions.unpack _ _ _ _ _ (dispatchState st) fam paid.data.2.clean]
      simp only [unpackResult, packWrite, writeValue_header]
      exact handler.unpack unary route step read unpack decoder encoder putWord entered paid
    rw [show unaryArgs 46 sel fmt = [46,sel,fmt] from rfl,
      conversions.pack _ _ _ _ _ (dispatchState st) fam paid.data.2.clean]
    simp only [packResult, packWrite, writeValue_header]
    exact handler.pack unary route step read pack encoder entered paid
  have invalid : tag%16 = 15 ∧ tail.headD 0 < 15 := by
    by_cases escape : tag%16 = 15
    · have small : ¬ 15 ≤ tail.headD 0 := fun h => bad (fun _ => h)
      refine ⟨escape,?_⟩
      simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at small ⊢
      omega
    exact False.elim (bad (fun eq => False.elim (escape eq)))
  rw [if_pos invalid]
  exact Link.ThroughMemory.done failed


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
