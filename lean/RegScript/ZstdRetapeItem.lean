import RegScript.ZstdRetape
import RegScript.ZstdRetapePrefix
import RegScript.ZstdTransport

/-! Recheck the selector, prefix, replacement tape and all blocks
of an already decoded presentation at the same physical size. -/
namespace RegScript.Zstd

open WordEncoding (Byte)

private def bytes (body : List Byte) : ByteArray :=
  ⟨(body.map UInt8.ofBitVec).toArray⟩

def taggedItem (body : List Byte) : ByteArray :=
  ⟨(0x04 :: body.map UInt8.ofBitVec).toArray⟩

def TapeFits (size : Nat) (tape : ByteArray) : Prop :=
  tape.size = (choiceBits size + 7) / 8 ∧
    (choiceBits size % 8 ≠ 0 →
      ∃ last, (tape.data.toList.map UInt8.toBitVec).getLast? = some last ∧
        last.toNat < 2^(choiceBits size % 8))

private theorem bytes_roundtrip (tape : ByteArray) :
    bytes (tape.data.toList.map UInt8.toBitVec) = tape := by
  simp [bytes, Function.comp_def]

private theorem tagged_decode (body : List Byte) (physical : Nat) :
    decodeWith wire (taggedItem body) physical =
      (admit body physical).bind (payload executable) := by
  rw [executable_eq]
  simp [taggedItem, decodeWith, Function.comp_def]

private theorem paged_payload {body physical h}
    (ok : admit body physical = some h) (large : 131072 < h.size) :
    payload executable h =
      runBlocks executable (some (pageSlot wordRead (bytes h.tape))) 16384
        (bytes h.payload) {} #[] h.size (ZstdBounds.blockLimit h.size) := by
  have nonempty : ¬ h.tape.isEmpty := mt (prefix_bounds ok).2.2.2.2.2.1.mp
    (Nat.not_le_of_gt large)
  rw [payload, if_neg nonempty, if_neg (Nat.not_le_of_gt large)]
  rfl

/-- Changing only the schedule preserves the length and either
rejects or produces the identical output and full sequence trace. -/
theorem decode_retape {body physical result}
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size) {tape : ByteArray}
    (fits : TapeFits result.output.size tape) :
    let item := taggedItem (retape body tape)
    item.size = (taggedItem body).size ∧
      decodeWith wire item physical =
        (if (Native.matchesOf result.trace).all (Native.accepts (pageSlot wordRead tape))
          then some result else none) ∧
      ZstdTransport.spec item physical =
        (decodeWith wire item physical).map
          (fun r => ⟨r.output.toList, some tape⟩) := by
  rw [tagged_decode] at ok
  obtain ⟨h, admitted, parsed⟩ := Option.bind_eq_some_iff.mp ok
  have len := (payload_complete admitted parsed).1
  rw [len] at large fits
  obtain ⟨same, changed⟩ := admit_retape admitted large tape fits.1 fits.2
  dsimp only
  refine ⟨by simp [taggedItem, ByteArray.size, same], ?_, ?_⟩
  · rw [paged_payload admitted large] at parsed
    rw [tagged_decode, changed, Option.bind_some, paged_payload changed large]
    dsimp only
    rw [bytes_roundtrip]
    exact Native.run_again parsed _
  · let new : Prefix := {h with tape := tape.data.toList.map UInt8.toBitVec}
    have nonempty : ¬ new.tape.isEmpty := mt (prefix_bounds changed).2.2.2.2.2.1.mp
      (Nat.not_le_of_gt large)
    rw [tagged_decode, changed, Option.bind_some, executable_eq]
    change ZstdTransport.spec _ _ = (payload wire new).map _
    have resolve : ZstdTransport.spec (taggedItem (retape body tape)) physical =
        ((admit (retape body tape) physical).bind fun header =>
          (payload wire header).bind fun r => some (ZstdTransport.Candidate.mk r.output.toList
            (if header.tape.isEmpty then none else some (bytes header.tape)))) := by
      simp [ZstdTransport.spec, ZstdTransport.usingReaders, taggedItem, Function.comp_def]
      rfl
    rw [resolve, changed, Option.bind_some]
    have eq : bytes new.tape = tape := bytes_roundtrip tape
    change ((payload wire new).bind fun r => some (ZstdTransport.Candidate.mk r.output.toList
      (if new.tape.isEmpty then none else some (bytes new.tape)))) = _
    rw [if_neg nonempty, eq]
    cases payload wire new <;> rfl

end RegScript.Zstd
