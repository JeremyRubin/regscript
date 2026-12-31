import RegScript.Nano.Hashing.ShaMessage
import RegScript.Nano.Admission.Auth
import RegScript.Nano.Receipt.Pooled
import RegScript.Nano.Control.Control
import RegScript.Nano.Bank.Effects
import RegScript.Nano.Curve
import RegScript.Nano.Curve.Signature
import RegScript.BaseMode
import RegScript.ActiveBase
import RegScript.Nano.Bank.ActiveEffects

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

/-- Authenticate with the Nano commitment and signature services, run
the compiled active scanner, then publish the independently metered
receipt. The caller supplies the same authenticated paths as TXGET. -/
def active (decode : ReleaseHost.Decoder)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (paths : ReleaseHost.Paths tx) (ticks : UInt32) :=
  ReleaseHost.withInput tx idx witness paths fun ctx =>
    Auth.presented decode crypto curveDomain
      (fun host items size => Pooled.run (Control.activeRunWithEffects (Bank.activeEffects ctx))
        host items size ticks) tx idx witness

theorem active_eq (decode : ReleaseHost.Decoder) : active decode = BaseMode.active decode := by
  funext tx idx witness paths ticks
  unfold active BaseMode.active BaseMode.activeComparing
  apply congrArg (ReleaseHost.withInput tx idx witness paths)
  funext ctx
  rw [Auth.presented_eq _ _ _ _ _ _ _ crypto_eq curveDomain_eq]
  simp only [Pooled.run_eq, Control.activeRunWithEffects_eq, Bank.activeEffects_eq]

end RegScript.NanoBase
