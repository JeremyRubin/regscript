import RegScript.NanoDirectory
import RegScript.NanoTx
import RegScript.NanoFourH
import RegScript.ReleasePresented

namespace RegScript.NanoBase.Auth

open RegScript.ReleaseHost

private def tag (value : UInt8) (bs : Bytes) : Bool :=
  bs.head?.any fun b => byteEq b value

private theorem tag_eq (v : UInt8) (bs : Bytes) : tag v bs = (bs.head? == some v) := by
  cases bs <;> simp [tag, byteEq_eq]

def authenticate (sha : Bytes → Bytes) (spent : Host.Output) (witness : List Bytes) :
    Option Envelope := do
  let physical := witnessSize witness
  let last :: tail := witness.reverse | none
  let (items, annex) := if tag 0x50 last then (tail, some last) else (last :: tail, none)
  let [control, item, stream] := items | none
  let 0xdb :: path := control | none
  guard (path.length % 32 == 0 && !natLt 4096 path.length)
  let tapLeaf (p : Bytes) := Host.tagged sha "TapLeaf" (0xda :: varBytes p)
  let program ← resolveWith decode (fun p => bytesEq spent.script
    ([0x52, 0x20] ++ merkleRoot sha path (tapLeaf p))) item physical
  let leaf := tapLeaf program
  let (header, _) ← Directory.readHeader (program.map UInt8.toFin)
  return ⟨program, stream, leaf, annex, physical, header.declared⟩

theorem authenticate_eq (sha : Bytes → Bytes) (spent : Host.Output) (witness : List Bytes) :
    authenticate sha spent witness = authenticateUsing sha FourHWire.decode spent witness := by
  unfold authenticate authenticateUsing
  simp only [tag_eq, decode_eq, bytesEq_eq, merkleRoot_eq, varBytes_eq, witnessSize_eq, Directory.readHeader_eq, natLt_eq]
  repeat' split <;> simp_all

def presented (crypto : Host.Crypto) (domain : Nat → Bytes → Bool)
    (verify : VerifyPresented) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) : PooledEntry.Observation :=
  (do
    let input ← tx.inputs[idx.toNat]?
    let e ← authenticate crypto.sha256 input.spent witness
    let stream :: item :: tail := witness | none
    let ctx : VM.Context := {
      sha256 := crypto.sha256, sha1 := crypto.sha1, ripemd160 := crypto.ripemd160
      schnorr := crypto.schnorr, sighash := sighash crypto.sha256 tx idx e.leaf e.annex
      lockTime := tx.lockTime, sequence := input.sequence, version := tx.version.toNat }
    let host : ReleaseMachine.Host := {
      context := ctx, domain, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg)
      mainSize := 0, siteAt := fun _ _ => none }
    return verify host (stream :: e.program :: tail) item.length).getD CSource.ReleasePublic.zero

theorem presented_eq (crypto : Host.Crypto) (domain : Nat → Bytes → Bool)
    (verify : VerifyPresented)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (h : crypto = ⟨Hash.sha256, Hash.ripemd160, Hash.sha1, VM.Schnorr.verify Hash.sha256⟩)
    (hd : domain = VM.validDomain) :
    presented crypto domain verify tx idx witness = ReleaseHost.presented FourHWire.decode verify tx idx witness := by
  subst crypto
  subst domain
  simp only [presented, authenticate_eq, sighash_eq]
  rfl

end RegScript.NanoBase.Auth
