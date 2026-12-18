import RegScript.ZstdDecode
import RegScript.ReleaseHost

/-! Resident verification uses the executable Lean decoder. Reject P2
before decoding, since this VM does not check scheduled execution reads. -/
namespace RegScript.ZstdHost

def decode : ReleaseHost.Decoder := fun item physical => do
  let 0x04 :: body := item.data.toList | none
  let header ← Zstd.admit (body.map UInt8.toBitVec) physical
  guard header.tape.isEmpty
  let result ← Zstd.payload Zstd.executable header
  return result.output.toList

/-- Filtering by decoded size gives the same answer as checking for an
empty tape before decoding. This holds on invalid inputs as well. -/
theorem decode_eq (item : ByteArray) (physical : Nat) :
    decode item physical = (do
      let result ← Zstd.decodeWith Zstd.wire item physical
      guard (result.output.size ≤ 131072)
      return result.output.toList) := by
  rw [← Zstd.executable_eq]
  unfold decode Zstd.decodeWith
  split
  case h_2 => split <;> first | rfl | grind
  rename_i body h
  rw [h]
  simp only [bind, Option.bind_assoc]
  cases admitted : Zstd.admit (body.map UInt8.toBitVec) physical with
  | none => rfl
  | some header =>
    have resident := (Zstd.prefix_bounds admitted).2.2.2.2.2.1
    cases parsed : Zstd.payload Zstd.executable header with
    | none =>
      cases tape : header.tape.isEmpty <;> simp [guard, parsed] <;> rfl
    | some result =>
      have len := (Zstd.payload_complete admitted parsed).1
      simp at resident
      simp [guard, resident, parsed, len]

end RegScript.ZstdHost
