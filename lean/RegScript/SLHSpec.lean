import RegScript.Hash
import RegScript.Common

/-! Pure SLH-DSA-SHA2-128s verification (FIPS 205, section 11.2.1).
Addresses use the standard 22-byte compressed SHA2 encoding. -/

namespace RegScript.SLH128s
open VM (bigEndian unsigned)

def hash16 (data : Bytes) : Bytes := (Hash.sha256 data).take 16

@[simp] theorem hash16_length (data : Bytes) : (hash16 data).length = 16 := by
  simp [hash16]

/-- WOTS+ chain from an intermediate 16-byte node. The prefix ends with
the four-byte chain number. Each round appends its own hash address. -/
def chainFrom (pre : Bytes) (first rounds : Nat) (node : Bytes) : Bytes :=
  match rounds with
  | 0 => node
  | n + 1 => chainFrom pre (first + 1) n (hash16 (pre ++ bigEndian first 4 ++ node))

/-- Fold authentication nodes from leaf to root. The prefix ends with the
keypair address. A right child places its sibling first. -/
def pathFrom (pre : Bytes) (level index : Nat) (node : Bytes) : List Bytes → Bytes
  | [] => node
  | sibling :: rest =>
    let children := if index % 2 == 0 then node ++ sibling else sibling ++ node
    let parent := hash16 (pre ++ bigEndian (level + 1) 4 ++ bigEndian (index / 2) 4 ++ children)
    pathFrom pre (level + 1) (index / 2) parent rest

end RegScript.SLH128s
