import RegScript.ReleasePolicy
import RegScript.ReleaseConstantFields
import RegScript.Hash

namespace RegScript.ReleaseMachine
open VM CSource

/-- The first six SPECSTR values are tag digests. The last is the
literal pure-mode prefix, including the context length. -/
def specialStrings : List Bytes :=
  let tags := ["TapLeaf", "TapBranch", "TapSighash", "TapTweak", "BIP0340/challenge",
    "RegisterScript/BIP340SCHNORR/expand"]
  (tags.map fun tag => Hash.sha256 tag.toUTF8.data.toList) ++
    [0 :: 30 :: "Bitcoin/P2MR/SLH-DSA-SHA2-128s".toUTF8.data.toList]

theorem specialStrings_length : specialStrings.length = ReleaseConstantFields.lastID + 1 := rfl

def specialString (fromC : Bool) (dst : Nat) : Op Unit := do
  let _ ← (ReleaseEffects.choose fromC none).codeByte
  let id ← ReleaseEffects.compactCode fromC
  let value ← liftM specialStrings[id.toNat]?
  debit 4
  (ReleaseEffects.choose fromC none).write dst value

/-- The escape replaces the CompactSize prefix. An ordinary constant
keeps its complete length field for the shared literal handler. -/
def constant (fromC : Bool) (host : Host) (ords : List Nat) (dst : Nat) : Op Unit := fun s =>
  if s.code.head? = some 255 then specialString fromC dst s
  else runArm fromC host ords 0 dst .literal s

theorem constant_eq (host : Host) (ords : List Nat) (dst : Nat) :
    constant true host ords dst = constant false host ords dst := by
  funext s
  simp [constant,specialString,runArm,ReleaseRoute.Test.matches_eq,ReleaseRoute.Test.wire]

end RegScript.ReleaseMachine
