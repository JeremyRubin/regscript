import RegScript.Nano.Program.CompiledBytes
import RegScript.Nano.Presented.Frame
import RegScript.Nano.Hashing.AllSighash
import RegScript.Nano.Hashing.Hash
import RegScript.Nano.Admission.HeaderFacts
import RegScript.Nano.Transaction.Tx
import RegScript.Nano.Admission.CandidateInput
import RegScript.Nano.FourH
import RegScript.ReleasePresented

namespace RegScript.NanoBase.Auth

open RegScript.ReleaseHost

private def tag (value : UInt8) (bs : Bytes) : Bool :=
  bs.head?.any fun b => byteEq b value

private theorem tag_eq (v : UInt8) (bs : Bytes) : tag v bs = (bs.head? == some v) := by
  cases bs <;> simp [tag, byteEq_eq]

theorem root_width (path leaf : Bytes) (width : leaf.length = 32) :
    (Host.merkleRoot Hash.sha256 path leaf).length = 32 := by
  unfold Host.merkleRoot
  generalize List.range (path.length / 32) = indices
  suffices ∀ (root suffix : Bytes), root.length = 32 →
      ((indices.foldl (fun (rs : Bytes × Bytes) _ =>
        let x := rs.2.take 32
        (Host.tagged Hash.sha256 "TapBranch" (if rs.1 < x then rs.1 ++ x else x ++ rs.1),
          rs.2.drop 32)) (root, suffix)).1).length = 32 by
    exact this _ _ width
  induction indices with
  | nil => simp
  | cons _ rest ih =>
    intro root suffix _
    apply ih
    simp [Host.tagged]

private theorem script_eq (script path p : Bytes) :
    let expected := [0x52, 0x20] ++ Host.merkleRoot Hash.sha256 path
      (Host.tagged Hash.sha256 "TapLeaf" (0xda :: Host.varBytes p))
    Buffer.commitment script expected = (script == expected) := by
  apply Buffer.equal_eq
  have width := root_width path (Host.tagged Hash.sha256 "TapLeaf" (0xda :: Host.varBytes p))
    (Hash.sha256_length _)
  simp [width]

/-- Entry-point denotation runs one raw commitment circuit, specialized
only on input lengths. Call CompiledMerkle.compute directly to execute
its numbered gates even in an optimized binary. -/
def rawCommitment (program path script : Bytes) : Bool :=
  CompiledMerkle.compute program.toArray.toVector path.toArray.toVector script.toArray.toVector

private theorem rawCommitment_eq (program path script : Bytes) :
    rawCommitment program path script = CompiledMerkle.committed program path script := by
  simpa [rawCommitment] using CompiledMerkle.compute_eq
    program.toArray.toVector path.toArray.toVector script.toArray.toVector

private def packedCommitment (program path script : Bytes) : Bool :=
  Buffer.commitment script ([0x52,0x20] ++ merkleRoot sha256 path
    (Host.tagged sha256 "TapLeaf" (0xda :: varBytes program)))

@[csimp] private theorem rawCommitment_packed : rawCommitment = packedCommitment := by
  funext program path script
  rw [rawCommitment_eq, packedCommitment, sha256_eq, varBytes_eq, merkleRoot_eq, script_eq, CompiledMerkle.committed]

def selectProgram (item path script : Bytes) (physical : Nat) : Option Candidate.Selected :=
  CandidateFrame.evaluate item path script physical

private theorem selectProgram_eq (item path script : Bytes) (physical : Nat) :
    selectProgram item path script physical =
      (resolveWith FourHWire.decode (fun p => CompiledMerkle.committed p path script) item physical).map
        (fun p => ⟨p,Candidate.tapLeaf p⟩) := by
  rw [selectProgram,CandidateFrame.evaluate_eq]
  unfold resolveWith
  change (if item.length ≤ physical ∧ physical ≤ Compute.blockLimit then _ else none) = _
  by_cases bounds : item.length ≤ physical ∧ physical ≤ Compute.blockLimit
  · simp only [bounds,guard,bind_pure_comp,Candidate.spec]
    cases CompiledMerkle.committed item path script <;> simp
    cases decoded : FourHWire.decode ⟨item.toArray⟩ physical with
    | none => rfl
    | some extra =>
      cases good : CompiledMerkle.committed extra path script <;> simp [Function.comp_def,good,failure]
  · simp [bounds,guard,failure]

private def selectPacked (item path script : Bytes) (physical : Nat) :=
  (resolveWith decode (fun p => packedCommitment p path script) item physical).map
    (fun p => (⟨p,Host.tagged sha256 "TapLeaf" (0xda :: varBytes p)⟩ : Candidate.Selected))

@[csimp] private theorem select_packed : selectProgram = selectPacked := by
  funext item path script physical
  rw [selectProgram_eq, selectPacked, ← rawCommitment_packed, decode_eq, sha256_eq, varBytes_eq]
  simp only [rawCommitment_eq, Candidate.tapLeaf]

private def authenticatePacked (spent : Host.Output) (witness : List Bytes) :
    Option Envelope := do
  let physical := witnessSize witness
  let last :: tail := witness.reverse | none
  let (items, annex) := if tag 0x50 last then (tail, some last) else (last :: tail, none)
  let [control, item, stream] := items | none
  let 0xdb :: path := control | none
  guard (path.length % 32 == 0 && !natLt 4096 path.length)
  let c ← selectProgram item path spent.script physical
  let header ← HeaderFacts.evaluate c.program
  return ⟨c.program, stream, c.leafHash, annex, physical, header.declared⟩

private theorem authenticatePacked_eq (spent : Host.Output) (witness : List Bytes) :
    authenticatePacked spent witness = authenticateUsing Hash.sha256 FourHWire.decode spent witness := by
  unfold authenticatePacked authenticateUsing
  simp only [tag_eq, selectProgram_eq, CompiledMerkle.committed, Candidate.tapLeaf, witnessSize_eq, HeaderFacts.evaluate_eq, natLt_eq]
  repeat' split <;> simp_all
  all_goals
    congr 1
    funext _
    generalize resolveWith _ _ _ _ = resolved
    cases resolved <;> simp [Option.bind_map, Function.comp_def]

def authenticate := PresentedFrame.authenticate

theorem authenticate_eq (spent : Host.Output) (witness : List Bytes) :
    authenticate spent witness = authenticateUsing Hash.sha256 FourHWire.decode spent witness := by
  exact PresentedFrame.authenticate_eq spent witness

@[csimp] private theorem authenticate_packed : authenticate = authenticatePacked := by
  funext spent witness
  exact (authenticate_eq spent witness).trans (authenticatePacked_eq spent witness).symm

def presented (decoder : Decoder)
    (crypto : Host.Crypto) (domain : Nat → Bytes → Bool)
    (verify : VerifyPresented) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) : PooledEntry.Observation :=
  (do
    let input ← tx.inputs[idx.toNat]?
    let e ← authenticateUsing crypto.sha256 decoder input.spent witness
    let stream :: item :: tail := witness | none
    let ctx : VM.Context := {
      sha256 := crypto.sha256, sha1 := crypto.sha1, ripemd160 := crypto.ripemd160
      schnorr := crypto.schnorr, sighash := AllSighash.evaluate tx idx e.leaf e.annex
      lockTime := tx.lockTime, sequence := input.sequence, version := tx.version.toNat }
    let host : ReleaseMachine.Host := {
      context := ctx, domain, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg)
      mainSize := 0, siteAt := fun _ _ => none }
    return verify host (stream :: e.program :: tail) item.length).getD CSource.ReleasePublic.zero

theorem presented_eq (decoder : Decoder) (crypto : Host.Crypto) (domain : Nat → Bytes → Bool)
    (verify : VerifyPresented)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (h : crypto = ⟨Hash.sha256, Hash.ripemd160, Hash.sha1, VM.Schnorr.verify Hash.sha256⟩)
    (hd : domain = VM.validDomain) :
    presented decoder crypto domain verify tx idx witness = ReleaseHost.presented decoder verify tx idx witness := by
  subst crypto
  subst domain
  simp only [presented, AllSighash.evaluate_eq]
  rfl

end RegScript.NanoBase.Auth
