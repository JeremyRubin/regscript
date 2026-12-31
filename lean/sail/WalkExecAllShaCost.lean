import WalkExecAllShaReady
import ExecStreamFee
import ExecStreamFinishCode
import ExecExtensionCost

/-! The high bit distinguishes finalization from continuation. Reading
  back the packed four-byte word recovers the same mode and framing
  flags used in the compression and descriptor charges. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word txget : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha

variable {f : Fields} {raw : Bytes} {parts : List Bytes} {ptr sha : Nat}

private theorem signedMode (f : Fields) {args : Bytes} (encoding : Encoding args f) :
    flag f < 256 ∧
    rv.mask (srai (rv.signed 8 (flag f)) 63) 72 = 72 * (streamFinal f).toNat ∧
    rv.mask (flag f) 128 = 128 * (streamFinal f).toNat ∧
    (rv.signedKey (rv.signed 8 (flag f)) ≥ rv.signedKey 0 ↔ streamFinal f = false) := by
  have byte (z : UInt8) (w n h : Nat) (framed : Bool) :
      let f := pack z w n framed h
      flag f < 256 ∧
      rv.mask (srai (rv.signed 8 (flag f)) 63) 72 = 72 * (streamFinal f).toNat ∧
      rv.mask (flag f) 128 = 128 * (streamFinal f).toNat ∧
      (rv.signedKey (rv.signed 8 (flag f)) ≥ rv.signedKey 0 ↔ streamFinal f = false) := by
    dsimp only
    rw [flag_pack]
    exact (show ∀ i : Fin 256, let final := streamFinal (pack (UInt8.ofFin i) 0 0 false 0)
      i.val < 256 ∧ rv.mask (srai (rv.signed 8 i.val) 63) 72 = 72 * final.toNat ∧
      rv.mask i.val 128 = 128 * final.toNat ∧
      (rv.signedKey (rv.signed 8 i.val) ≥ rv.signedKey 0 ↔ final = false) by decide +kernel) z.toFin
  cases encoding <;> exact byte _ _ _ _ _

def fieldWord (f : Fields) :=
  flag f + 256 * (f.width + 256 * (f.count + 256 * f.framed.toNat))

theorem fieldWord.read (fields : Stream.Metadata t m (flag f) f.width f.count f.framed) :
    readLE m 4 (ExtensionOp.base t+1236) = fieldWord f := by
  unfold fieldWord
  rw [← fields.modeByte,← fields.output,← fields.entries,← fields.framing]
  rfl

theorem fieldWord.unpack (encoding : Encoding args f) :
    rv.mask (fieldWord f) 255 = flag f ∧
    rv.mask (fieldWord f) 128 = 128 * (streamFinal f).toNat ∧
    rv.right (fieldWord f) 24 = f.framed.toNat := by
  obtain ⟨_,_,width,count⟩ := encoding.bounds
  obtain ⟨small,_,flagBit,_⟩ := signedMode f encoding
  have first : rv.mask (fieldWord f) 255 = flag f := by
    rw [show rv.mask (fieldWord f) 255 = fieldWord f % 256 from Nat.and_two_pow_sub_one_eq_mod _ 8]
    unfold fieldWord
    omega
  refine ⟨first,?_,?_⟩
  · rw [← flagBit,← first]
    exact (Nat.and_assoc (fieldWord f) 255 128).symm
  rw [show rv.right (fieldWord f) 24 = fieldWord f / 16777216 from Nat.shiftRight_eq_div_pow _ 24]
  unfold fieldWord
  omega

theorem streamFee (encoding : Encoding args f) (current : StreamReady e t u m f ptr raw parts)
    (count : parts.length ≤ 64) (total : parts.flatten.length ≤ 520 * parts.length) :
    let n := rv.right (rv.plus (u 10) (rv.mask (srai (rv.signed 8 (flag f)) 63) 72)) 6
    n = streamBlocks f raw parts ∧
    rv.plus n (rv.right (rv.plus (u 18) 7) 3) = streamCost f raw parts ∧
    (rv.signedKey (rv.signed 8 (flag f)) ≥ rv.signedKey 0 ↔ streamFinal f = false) := by
  obtain ⟨_,pad,_,update⟩ := signedMode f encoding
  have size := current.span.bounds.2
  have n : u 10 ≤ 33855 := by rw [current.length]; split <;> omega
  have small : (streamFinal f).toNat ≤ 1 := by cases streamFinal f <;> decide
  have fee : rv.right (rv.plus (u 18) 7) 3 = VM.units parts.length := by
    rw [current.count,show rv.plus parts.length 7 = parts.length + 7 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.shiftRight_eq_div_pow _ 3
  dsimp only
  rw [pad,show rv.plus (u 10) (72 * (streamFinal f).toNat) = u 10 + 72 * (streamFinal f).toNat
    from Nat.mod_eq_of_lt (by omega),fee]
  have blocks : rv.right (u 10 + 72 * (streamFinal f).toNat) 6 = streamBlocks f raw parts := by
    rw [current.length,show ∀ x, rv.right x 6 = x/64 from fun x => Nat.shiftRight_eq_div_pow x 6]
    unfold streamBlocks streamFinal
    cases f.mode <;> rfl
  refine ⟨blocks,?_,update⟩
  rw [blocks,streamCost,Nat.add_comm]
  have smallBlocks : streamBlocks f raw parts ≤ 530 := by
    rw [← blocks,show ∀ x, rv.right x 6 = x/64 from fun x => Nat.shiftRight_eq_div_pow x 6]
    omega
  exact Nat.mod_eq_of_lt (by unfold VM.units; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
