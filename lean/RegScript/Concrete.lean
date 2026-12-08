import RegScript.Execute
import RegScript.Hash
import RegScript.Schnorr

namespace RegScript.Host

def crypto : Crypto where
  sha256 := Hash.sha256
  ripemd160 := Hash.ripemd160
  sha1 := Hash.sha1
  schnorr := VM.Schnorr.verify Hash.sha256

/-- Validate a P2MR register input with the concrete hash and curve algorithms. -/
def checkInput := validate crypto

end RegScript.Host
