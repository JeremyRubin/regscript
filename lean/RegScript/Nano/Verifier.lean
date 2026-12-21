import RegScript.Nano.Hashing.ShaMessage
import RegScript.Nano.Admission.Auth
import RegScript.Nano.Receipt.Pooled
import RegScript.Nano.Control.Control
import RegScript.Nano.Bank.Effects
import RegScript.Nano.Curve
import RegScript.Nano.Curve.Signature
import RegScript.BaseMode

namespace RegScript.NanoBase

/-- The same length-specialized circuit specifies every SHA-256 in a
spend, including the signature challenge and addressed hash rounds. -/
def hashMessage (input : Bytes) := ShaMessage.compute input.toArray.toVector

theorem hashMessage_eq : hashMessage = Hash.sha256 := by
  funext input
  simpa [hashMessage] using ShaMessage.compute_eq input.toArray.toVector

@[csimp] private theorem hashMessage_packed : hashMessage = sha256 :=
  hashMessage_eq.trans sha256_eq.symm

private def signed := CurveSignature.verify
private def packedSigned := schnorr hashMessage

@[csimp] private theorem signed_packed : signed = packedSigned := by
  rw [signed, packedSigned, CurveSignature.verify_eq, schnorr_eq, hashMessage_eq]

def crypto : Host.Crypto := ⟨hashMessage, ripemd160, sha1, signed⟩

private theorem crypto_eq : crypto =
    ⟨Hash.sha256, Hash.ripemd160, Hash.sha1, VM.Schnorr.verify Hash.sha256⟩ := by
  rw [crypto, hashMessage_eq, sha1_eq, ripemd160_eq, signed, CurveSignature.verify_eq]

def verifyWith (decode : ReleaseHost.Decoder)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :=
  Auth.presented decode crypto curveDomain
    (fun host items size => Pooled.run (Control.runWithEffects Bank.interpreterEffects)
      host items size ticks) tx idx witness

/-- CLI comparison for any common resident decoder, including compact Zstd. -/
theorem verifyWith_eq (decode : ReleaseHost.Decoder) :
    verifyWith decode = BaseMode.verifyUsing decode Hash.sha256 := by
  funext tx idx witness ticks
  unfold verifyWith
  rw [Auth.presented_eq _ _ _ _ _ _ _ crypto_eq curveDomain_eq]
  simp only [Pooled.run_eq, Control.runWithEffects_eq, Bank.interpreterEffects_eq, Scanner.frame_eq]
  rfl

end RegScript.NanoBase
