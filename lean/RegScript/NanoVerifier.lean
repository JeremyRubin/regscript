import RegScript.NanoAuth
import RegScript.NanoPooled
import RegScript.NanoControl
import RegScript.NanoBankEffects
import RegScript.NanoCurve
import RegScript.BaseMode

namespace RegScript.NanoBase

def crypto : Host.Crypto := ⟨sha256, ripemd160, sha1, schnorr sha256⟩

private theorem crypto_eq : crypto =
    ⟨Hash.sha256, Hash.ripemd160, Hash.sha1, VM.Schnorr.verify Hash.sha256⟩ := by
  rw [crypto, sha256_eq, sha1_eq, ripemd160_eq, schnorr_eq]

def verify (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (ticks : UInt32) :=
  Auth.presented crypto curveDomain
    (fun host items size => Pooled.run (Control.runWithEffects Bank.interpreterEffects)
      host items size ticks) tx idx witness

theorem verify_eq : verify = BaseMode.verify := by
  funext tx idx witness ticks
  unfold verify
  rw [Auth.presented_eq _ _ _ _ _ _ crypto_eq curveDomain_eq]
  simp only [Pooled.run_eq, Control.runWithEffects_eq, Bank.interpreterEffects_eq, Scanner.frame_eq]
  rfl

end RegScript.NanoBase
