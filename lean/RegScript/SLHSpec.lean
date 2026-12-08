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

def bitcoinContext : Bytes := "Bitcoin/P2MR/SLH-DSA-SHA2-128s".toUTF8.data.toList

def seedPad (pk : Bytes) : Bytes := pk.take 16 ++ List.replicate 48 0

def pureHeader (context pk : Bytes) : Bytes := pk ++ [0, context.length.toUInt8] ++ context

def opening (pk : Bytes) : Bytes := seedPad pk ++ pureHeader bitcoinContext pk

def commitment (pk : Bytes) : Bytes := Hash.sha256 (opening pk)

/-- The 30-byte H_msg output fits in the first block of MGF1. The counter
zero is the final four bytes of its input. -/
def messageDigest (seed header randomness message : Bytes) : Bytes :=
  let inner := Hash.sha256 (randomness ++ header ++ message)
  (Hash.sha256 (randomness ++ seed ++ inner ++ [0,0,0,0])).take 30

def bits (data : Bytes) (start width : Nat) : Nat :=
  (unsigned data >>> (data.length * 8 - (start + width))) % (2 ^ width)

/-- SHA2 compressed address up to the keypair field. The last eight address
bytes are supplied by the operation (chain/step or height/index). -/
def addressPrefix (pad : Bytes) (layer tree kind keypair : Nat) : Bytes :=
  pad ++ [layer.toUInt8] ++ bigEndian tree 8 ++ [kind.toUInt8] ++ bigEndian keypair 4

/-- Read one 16-byte signature element at position i. All calls in the
public verifier are within the checked 491-element signature. -/
def element (sig : Bytes) (i : Nat) : Bytes := (sig.drop (16 * i)).take 16

def authPath (sig : Bytes) (start height : Nat) : List Bytes :=
  (List.range height).map (fun i => element sig (start + i))

def forsIndex (digest : Bytes) (i : Nat) : Nat := i * 2 ^ 12 + bits digest (12 * i) 12

def forsTree (pre : Bytes) (index : Nat) (secret : Bytes) (siblings : List Bytes) : Bytes :=
  let node := hash16 (pre ++ bigEndian 0 4 ++ bigEndian index 4 ++ secret)
  pathFrom pre 0 index node siblings

def signatureForsTree (pre digest sig : Bytes) (i : Nat) : Bytes :=
  let first := 1 + i * 13
  forsTree pre (forsIndex digest i) (element sig first) (authPath sig (first + 1) 12)

/-- Algorithm 17: recover fourteen roots of height 12 and compress them
under the FORS_ROOTS domain. Signature element zero is the randomizer. -/
def forsRootInput (pad digest sig : Bytes) (tree leaf : Nat) : Bytes :=
  let pre := addressPrefix pad 0 tree 3 leaf
  let roots := (List.range 14).flatMap (signatureForsTree pre digest sig)
  addressPrefix pad 0 tree 4 leaf ++ List.replicate 8 0 ++ roots

def forsRoot (pad digest sig : Bytes) (tree leaf : Nat) : Bytes :=
  hash16 (forsRootInput pad digest sig tree leaf)

/-- Algorithm 8: 32 message nibbles followed by the three hexadecimal
digits of their checksum, most significant digit first. -/
def wotsDigits (node : Bytes) : List Nat :=
  let digits := (List.range 32).map (fun i => bits node (4 * i) 4)
  let checksum := (digits.map (fun d => 15 - d)).sum
  digits ++ [checksum / 256, checksum / 16 % 16, checksum % 16]

def wotsEndpoint (pre sig : Bytes) (first chain digit : Nat) : Bytes :=
  chainFrom (pre ++ bigEndian chain 4) digit (15 - digit) (element sig (first + chain))

def wotsPkInput (pad node sig : Bytes) (layer tree leaf first : Nat) : Bytes :=
  let pre := addressPrefix pad layer tree 0 leaf
  let digits := wotsDigits node
  let endpoints := (List.range 35).flatMap (fun i => wotsEndpoint pre sig first i (digits[i]!))
  addressPrefix pad layer tree 1 leaf ++ List.replicate 8 0 ++ endpoints

def wotsPk (pad node sig : Bytes) (layer tree leaf first : Nat) : Bytes :=
  hash16 (wotsPkInput pad node sig layer tree leaf first)

/-- Algorithm 11: reconstruct one XMSS root from its WOTS+ key and nine
authentication nodes. Tree hashes clear the keypair field of the address. -/
def xmssRoot (pad node sig : Bytes) (layer tree leaf : Nat) : Bytes :=
  let first := 1 + 14 * 13 + layer * 44
  let wots := wotsPk pad node sig layer tree leaf first
  pathFrom (addressPrefix pad layer tree 2 0) 0 leaf wots (authPath sig (first + 35) 9)

/-- Algorithm 13: the low nine bits of this layer's tree address locate
the next XMSS leaf. The other bits identify its tree. -/
def hypertreeLayers (pad sig : Bytes) (layer count : Nat) (node : Bytes) (tree leaf : Nat) : Bytes :=
  match count with
  | 0 => node
  | n+1 => hypertreeLayers pad sig (layer+1) n (xmssRoot pad node sig layer tree leaf)
      (tree / 512) (tree % 512)

def hypertreeRoot (pad node sig : Bytes) (tree leaf : Nat) : Bytes :=
  hypertreeLayers pad sig 0 7 node tree leaf

/-- Algorithm 20 for SHA2-128s. The digest is split into 168 FORS bits,
the low 54 bits of a seven-byte tree and the low 9 bits of a two-byte leaf. -/
def computedRoot (pad header msg sig : Bytes) : Bytes :=
  let digest := messageDigest (pad.take 16) header (element sig 0) msg
  let tree := bits digest 170 54
  let leaf := bits digest 231 9
  hypertreeRoot pad (forsRoot pad digest sig tree leaf) sig tree leaf

/-- External Pure interface of FIPS 205 with an explicit application context. -/
def verifyPure (context pk msg sig : Bytes) : Bool :=
  context.length ≤ 255 && pk.length == 32 && sig.length == 7856 &&
    computedRoot (seedPad pk) (pureHeader context pk) msg sig == pk.drop 16

/-- Bitcoin profile: Pure verification of a 32-byte transaction digest. -/
def verify (pk msg sig : Bytes) : Bool :=
  msg.length == 32 && verifyPure bitcoinContext pk msg sig

theorem verify_iff (pk msg sig : Bytes) :
    verify pk msg sig = true ↔ msg.length = 32 ∧ pk.length = 32 ∧ sig.length = 7856 ∧
      computedRoot (seedPad pk) (pureHeader bitcoinContext pk) msg sig = pk.drop 16 := by
  have hctx : bitcoinContext.length ≤ 255 := by decide
  simp [verify, verifyPure, hctx, and_assoc]

end RegScript.SLH128s
