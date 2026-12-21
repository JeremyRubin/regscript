import RegScript.ReleaseTransport

/-! Replacing an item preserves the authenticated 0xda envelope when
the new item has the same length, misses the raw commitment and decodes
to the same program. Its own tape governs subsequent execution. -/
namespace RegScript.ReleaseRepack

open Host
open ReleaseTransport (committed leaf)

def replaceItem (witness : List Bytes) (item : Bytes) := witness.set 1 item

theorem replaceItem_size {witness stream old control annex item}
    (shape : witness = [stream, old, control] ++ annex)
    (same : List.length item = List.length old) :
    witnessSize (replaceItem witness item) = witnessSize witness := by
  simp [shape, replaceItem, witnessSize, same]

private theorem assembled {decode spent} {e : ReleaseHost.Envelope} {item path}
    (annex : ∀ a ∈ e.annex, a.head? = some 0x50)
    (aligned : path.length % 32 = 0) (bound : path.length ≤ 4096)
    (size : e.physical = witnessSize ([e.stream, item, 0xdb :: path] ++ e.annex.toList))
    (hash : e.leaf = leaf 0xda e.program)
    (header : ∃ h rest, Compute.readHeader (e.program.map UInt8.toFin) = some (h, rest) ∧
      e.declared = h.declared)
    (resolved : ReleaseHost.resolveWith decode (committed spent 0xda path) item e.physical =
      some e.program) :
    ReleaseHost.authenticateWith decode spent ([e.stream, item, 0xdb :: path] ++ e.annex.toList) =
      some e := by
  obtain ⟨h, rest, parsed, declared⟩ := header
  obtain ⟨program, stream, digest, opt, physical, amount⟩ := e
  simp only at *
  subst digest amount physical
  unfold committed leaf at resolved
  cases opt with
  | none =>
    simp at resolved
    simp [ReleaseHost.authenticateWith, ReleaseHost.authenticateUsing, guard, aligned,
      bound, leaf, parsed, resolved]
  | some a =>
    simp at resolved
    have tag := annex a rfl
    simp [ReleaseHost.authenticateWith, ReleaseHost.authenticateUsing, guard, aligned,
      bound, leaf, parsed, tag, resolved]

/-- Recover the tape from the selected decoder result. Erasure alone
does not determine which presentation was authenticated. -/
private theorem with_tape {decode spent item path tape} {e : ReleaseHost.Envelope}
    (erased : (ReleaseTransport.authenticate decode spent
      ([e.stream, item, 0xdb :: path] ++ e.annex.toList)).map ReleaseTransport.Input.envelope =
        some e)
    (miss : committed spent 0xda path item = false)
    (decoded : decode ⟨item.toArray⟩ e.physical = some ⟨e.program, some tape⟩) :
    ReleaseTransport.authenticate decode spent ([e.stream, item, 0xdb :: path] ++ e.annex.toList) =
      some ⟨e, some tape⟩ := by
  obtain ⟨input, ok, eq⟩ := Option.map_eq_some_iff.mp erased
  obtain ⟨old, p, shape, _, _, _, _, _, _, _, valid, _, choice⟩ :=
    ReleaseTransport.authenticate_valid ok
  rw [eq] at shape valid choice
  have aligned : item = old ∧ path = p := by simpa using shape
  obtain ⟨rfl, rfl⟩ := aligned
  rcases choice with ⟨raw, _⟩ | ⟨_, got⟩
  · rw [raw, miss] at valid
    contradiction
  · rw [decoded] at got
    have schedule : input.schedule = some tape :=
      (congrArg ZstdTransport.Candidate.schedule (Option.some.inj got)).symm
    rw [ok, ← eq, ← schedule]

/-- The physical witness size, authenticated leaf, declaration, stream
and annex survive. The replacement must miss raw authentication, since
a raw hit would suppress decoding even for a well-formed compact item. -/
theorem authenticate {spent witness input old path item tape}
    (ok : ReleaseTransport.authenticate ZstdTransport.spec spent witness = some input)
    (shape : witness = [input.envelope.stream, old, 0xdb :: path] ++ input.envelope.annex.toList)
    (same : item.length = old.length)
    (miss : committed spent 0xda path item = false)
    (decoded : ZstdTransport.spec ⟨item.toArray⟩ (witnessSize witness) =
      some ⟨input.envelope.program, some tape⟩) :
    witnessSize (replaceItem witness item) = witnessSize witness ∧
    ReleaseTransport.authenticate ZstdTransport.spec spent (replaceItem witness item) =
      some ⟨input.envelope, some tape⟩ := by
  have size := replaceItem_size shape same
  refine ⟨size, ?_⟩
  obtain ⟨original, p, orig, annex, aligned, bounded, physical, fits, cap, hash, valid, header, _⟩ :=
    ReleaseTransport.authenticate_valid ok
  have eq : old = original ∧ path = p := by simpa using shape.symm.trans orig
  obtain ⟨rfl, rfl⟩ := eq
  have replaced : replaceItem witness item =
      [input.envelope.stream, item, 0xdb :: path] ++ input.envelope.annex.toList := by
    simp [shape, replaceItem]
  rw [← physical] at decoded
  rw [replaced] at size ⊢
  apply with_tape _ miss decoded
  rw [ReleaseTransport.authenticate_erase]
  apply assembled annex aligned bounded (physical.trans size.symm) hash header
  simp [ReleaseHost.resolveWith, guard, same, fits, cap, miss, decoded, valid]

end RegScript.ReleaseRepack
