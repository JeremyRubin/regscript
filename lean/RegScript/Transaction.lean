import RegScript.Common

/-! P2MR framing and the BIP 341 signature message for the register leaf.
The transaction and the outputs it spends are the inputs supplied by chain validation.
Transaction IDs use their serialized outpoint byte order. -/

namespace RegScript.Host

structure Crypto where
  sha256 : Bytes → Bytes
  ripemd160 : Bytes → Bytes
  sha1 : Bytes → Bytes
  schnorr : VM.Domain → Bytes → Bytes → Bytes → Bool

structure Output where
  amount : UInt64
  script : Bytes
  deriving Repr

structure Input where
  txid : Vector UInt8 32
  index : UInt32
  spent : Output
  sequence : UInt32
  deriving Repr

structure Tx where
  version : UInt32
  lockTime : UInt32
  inputs : List Input
  outputs : List Output
  deriving Repr

def le (width n : Nat) : Bytes :=
  (List.range width).map (fun i => UInt8.ofNat (n >>> (8*i)))

def compact (n : Nat) : Bytes :=
  if n < 253 then le 1 n else if n < 65536 then 253 :: le 2 n
  else if n < 4294967296 then 254 :: le 4 n else 255 :: le 8 n

def varBytes (bs : Bytes) : Bytes := compact bs.length ++ bs

def Output.serialize (o : Output) := le 8 o.amount.toNat ++ varBytes o.script
def Input.prevout (i : Input) := i.txid.toArray.toList ++ le 4 i.index.toNat

def tagged (sha : Bytes → Bytes) (tag : String) (payload : Bytes) : Bytes :=
  let t := sha tag.toUTF8.data.toList
  sha (t ++ t ++ payload)

def leafHash (sha : Bytes → Bytes) (program : Bytes) : Bytes :=
  tagged sha "TapLeaf" (0xe8 :: varBytes program)

/-- Exact BIP 341 SigMsg with ext_flag=1, followed by the register leaf extension. -/
def sighashWithTag (tag : String) (sha : Bytes → Bytes) (tx : Tx) (index : UInt32)
    (leaf : Bytes) (annex : Option Bytes) (site : Nat) (t : UInt8) : Option Bytes := do
  guard ([0, 1, 2, 3, 0x81, 0x82, 0x83].contains t && site ≤ 0xffffffff)
  let input ← tx.inputs[index.toNat]?
  let anyone := t ≥ 0x80
  let mode := t.toNat % 4
  let common := if anyone then [] else
    sha (tx.inputs.flatMap Input.prevout) ++
    sha (tx.inputs.flatMap (fun i => le 8 i.spent.amount.toNat)) ++
    sha (tx.inputs.flatMap (fun i => varBytes i.spent.script)) ++
    sha (tx.inputs.flatMap (fun i => le 4 i.sequence.toNat))
  let allOut := if mode ≤ 1 then sha (tx.outputs.flatMap Output.serialize) else []
  let current := if anyone then input.prevout ++ input.spent.serialize ++ le 4 input.sequence.toNat
    else le 4 index.toNat
  let ann := (annex.map (fun a => sha (varBytes a))).getD []
  let single ← if mode = 3 then (tx.outputs[index.toNat]?).map (fun o => sha o.serialize) else some []
  let msg := [t] ++ le 4 tx.version.toNat ++ le 4 tx.lockTime.toNat ++ common ++ allOut ++
    [if annex.isSome then 3 else 2] ++ current ++ ann ++ single
  return tagged sha tag ([0] ++ msg ++ leaf ++ [0] ++ le 4 site)

abbrev sighash := sighashWithTag "TapSighash"

/-- Authenticated register leaf with its witness-funded execution budget. -/
structure Entry where
  context : VM.Context
  program : Bytes
  stream : Bytes
  budget : Nat

def witnessSize (items : List Bytes) : Nat :=
  (compact items.length).length +
    (items.map (fun b => (compact b.length).length + b.length)).sum

/-- Four work units per unit of input weight, including its 164 base WU. -/
abbrev workBudget (physical : Nat) : Nat := 656 + 4 * physical

abbrev workBudget32 (physical : UInt32) : UInt32 := 656 + 4 * physical

theorem workBudget32_nat (physical : Nat) (cap : physical ≤ 4000000) :
    (workBudget32 physical.toUInt32).toNat = workBudget physical := by
  simp [workBudget32, workBudget, UInt32.toNat_add, UInt32.toNat_mul]
  omega

def merkleRoot (sha : Bytes → Bytes) (siblings : Bytes) (leaf : Bytes) : Bytes :=
  ((List.range (siblings.length / 32)).foldl (fun (root, rest) _ =>
      let sibling := rest.take 32
      let pair := if root < sibling then root ++ sibling else sibling ++ root
      (tagged sha "TapBranch" pair, rest.drop 32)) (leaf, siblings)).1

def prepare (crypto : Crypto) (tx : Tx) (index : UInt32) (witness : List Bytes) :
    Option Entry := do
  let input ← tx.inputs[index.toNat]?
  let size := witnessSize witness
  guard (size ≤ 4000000)
  let last :: rest := witness.reverse | none
  let (items, annex) := if last.head? == some 0x50 then (rest, some last)
    else (last :: rest, none)
  let control :: program :: args := items | none
  let 0xe9 :: siblings := control | none
  guard (siblings.length % 32 = 0 && siblings.length ≤ 4096)
  let leaf := leafHash crypto.sha256 program
  let root := merkleRoot crypto.sha256 siblings leaf
  guard (root.length = 32 && input.spent.script == [0x52, 0x20] ++ root)
  let [stream] := args | none
  let ctx : VM.Context := {
    sha256 := crypto.sha256, sha1 := crypto.sha1, ripemd160 := crypto.ripemd160
    schnorr := crypto.schnorr, sighash := sighash crypto.sha256 tx index leaf annex
    lockTime := tx.lockTime, sequence := input.sequence, version := tx.version.toNat }
  return ⟨ctx, program, stream, workBudget size⟩

end RegScript.Host
