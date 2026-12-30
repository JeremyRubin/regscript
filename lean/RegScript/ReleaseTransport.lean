import RegScript.ZstdTransport
import RegScript.ReleaseHost

/-! Resolve a P2MR item before leaf-specific dispatch. Keep the form
and tape chosen by that same resolution through 0xda authentication. -/
namespace RegScript.ReleaseTransport

open Host ZstdTransport

structure Selection extends Candidate where
  compact : Bool

def leaf (version : UInt8) (program : Bytes) :=
  tagged Hash.sha256 "TapLeaf" (version :: varBytes program)

def committed (spent : Output) (version : UInt8) (path program : Bytes) :=
  spent.script == [0x52, 0x20] ++ merkleRoot Hash.sha256 path (leaf version program)

/-- After extracting the version and checking the control block, first
try the physical item verbatim. Even selector 04 cannot override a
successful raw commitment. Both checks use the same version and path. -/
def resolve (decode : Decoder) (spent : Output) (version : UInt8)
    (path item : Bytes) (physical : Nat) : Option Selection := do
  guard (item.length ≤ physical ∧ physical ≤ Compute.blockLimit)
  if committed spent version path item then return ⟨⟨item, none⟩, false⟩
  guard (version ≠ 0xc0)
  let decoded ← decode ⟨item.toArray⟩ physical
  guard (committed spent version path decoded.program)
  return ⟨decoded, true⟩

theorem raw_first (decode : Decoder) {spent version path item physical}
    (fits : item.length ≤ physical ∧ physical ≤ Compute.blockLimit)
    (raw : committed spent version path item) :
    resolve decode spent version path item physical = some ⟨⟨item, none⟩, false⟩ := by
  simp [resolve, guard, fits, raw]

/-- Tapscript authenticates only the physical bytes, independently of
the supplied decoder. A raw miss fails even for a valid compact item. -/
theorem tapscript_raw (decode : Decoder) (spent : Output) (path item : Bytes) (physical : Nat) :
    resolve decode spent 0xc0 path item physical =
      if item.length ≤ physical ∧ physical ≤ Compute.blockLimit ∧ committed spent 0xc0 path item
      then some ⟨⟨item, none⟩, false⟩ else none := by
  by_cases fits : item.length ≤ physical ∧ physical ≤ Compute.blockLimit
  · cases raw : committed spent 0xc0 path item <;> simp [resolve, guard, failure, fits, raw]
  · simp [resolve, guard, failure, fits, ← and_assoc]

/-- Both directions, including which exact candidate can be selected
when the original witness item fails the raw check. -/
theorem resolve_iff {decode spent version path item physical result} :
    resolve decode spent version path item physical = some result ↔
    item.length ≤ physical ∧ physical ≤ Compute.blockLimit ∧
      committed spent version path result.program ∧
      (result = ⟨⟨item, none⟩, false⟩ ∨
        (version ≠ 0xc0 ∧ committed spent version path item = false ∧ result.compact ∧
          decode ⟨item.toArray⟩ physical = some result.toCandidate)) := by
  constructor
  · intro ok
    by_cases fits : item.length ≤ physical ∧ physical ≤ Compute.blockLimit
    · refine ⟨fits.1, fits.2, ?_⟩
      cases raw : committed spent version path item with
      | true =>
        rw [raw_first decode fits raw] at ok
        cases ok
        exact ⟨raw, Or.inl rfl⟩
      | false =>
        simp [resolve, guard, fits, raw, Option.bind_eq_some_iff] at ok
        obtain ⟨eligible, c, decoded, valid, rfl⟩ := ok
        exact ⟨valid, Or.inr ⟨eligible, rfl, rfl, decoded⟩⟩
    · simp [resolve, guard, failure, fits] at ok
  · rintro ⟨room, cap, valid, rfl | ⟨eligible, miss, form, decoded⟩⟩
    · exact raw_first decode ⟨room, cap⟩ valid
    · obtain ⟨candidate, compact⟩ := result
      change compact = true at form
      subst compact
      change committed _ _ _ candidate.program = true at valid
      simp [resolve, guard, room, cap, eligible, miss, decoded, valid]

structure Input where
  envelope : ReleaseHost.Envelope
  schedule : Option ByteArray

private structure Frame where
  stream : Bytes
  item : Bytes
  path : Bytes
  annex : Option Bytes

private def unpack (witness : List Bytes) : Option Frame := do
  let last :: tail := witness.reverse | none
  let (items, annex) := if last.head? == some 0x50 then (tail, some last)
    else (last :: tail, none)
  let [control, item, stream] := items | none
  let 0xdb :: path := control | none
  guard (path.length % 32 == 0 && path.length ≤ 4096)
  return ⟨stream, item, path, annex⟩

private def finish (f : Frame) (physical : Nat) (program : Bytes) :
    Option ReleaseHost.Envelope := do
  let (header, _) ← Compute.readHeader (program.map UInt8.toFin)
  return ⟨program, f.stream, leaf 0xda program, f.annex, physical, header.declared⟩

/-- Authenticate the declared-bank leaf and retain the verified
schedule for subsequent execution reads. -/
def authenticate (decode : Decoder) (spent : Output) (witness : List Bytes) : Option Input := do
  let f ← unpack witness
  let physical := witnessSize witness
  let chosen ← resolve decode spent 0xda f.path f.item physical
  return ⟨← finish f physical chosen.program, chosen.schedule⟩

private def permit (accept : Option ByteArray → Bool) (input : Input) :
    Option ReleaseHost.Envelope := do
  guard (accept input.schedule)
  return input.envelope

private def project (accept : Option ByteArray → Bool) (decode : Decoder) :
    ReleaseHost.Decoder := fun item physical => do
  let c ← decode item physical
  guard (accept c.schedule)
  return c.program

private theorem resolve_project (accept : Option ByteArray → Bool)
    (rawOk : accept none = true) (decode : Decoder) (spent : Output) (f : Frame) (physical : Nat) :
    (do
      let c ← resolve decode spent 0xda f.path f.item physical
      permit accept ⟨← finish f physical c.program, c.schedule⟩) =
    (ReleaseHost.resolveWith (project accept decode) (committed spent 0xda f.path)
      f.item physical).bind (finish f physical) := by
  by_cases fits : f.item.length ≤ physical ∧ physical ≤ Compute.blockLimit
  · cases raw : committed spent 0xda f.path f.item with
    | true =>
      simp [resolve, ReleaseHost.resolveWith, guard, fits, raw, permit, rawOk]
    | false =>
      cases dec : decode ⟨f.item.toArray⟩ physical with
      | none => simp [resolve, ReleaseHost.resolveWith, project, guard, fits, raw, dec]
      | some c =>
        cases keep : accept c.schedule <;> cases ok : committed spent 0xda f.path c.program <;>
          simp [resolve, ReleaseHost.resolveWith, project, guard, failure, fits, raw, dec,
            permit, keep, ok]
  · simp [resolve, ReleaseHost.resolveWith, guard, failure, fits]

private theorem unpack_eq (decode : ReleaseHost.Decoder) (spent : Output) (witness : List Bytes) :
    ReleaseHost.authenticateWith decode spent witness =
    ((unpack witness).bind fun f =>
      (ReleaseHost.resolveWith decode (committed spent 0xda f.path) f.item
        (witnessSize witness)).bind (finish f (witnessSize witness))) := by
  unfold ReleaseHost.authenticateWith ReleaseHost.authenticateUsing unpack
  repeat' split <;> simp_all [Option.bind_assoc]
  all_goals rfl

private theorem authenticate_project (accept : Option ByteArray → Bool)
    (rawOk : accept none = true) (decode : Decoder) (spent : Output) (witness : List Bytes) :
    (authenticate decode spent witness).bind (permit accept) =
      ReleaseHost.authenticateWith (project accept decode) spent witness := by
  rw [unpack_eq, authenticate]
  cases unpack witness with
  | none => rfl
  | some f =>
    simp only [bind, Option.bind_some, Option.bind_assoc]
    exact resolve_project accept rawOk decode spent f (witnessSize witness)

/-- Erasing the tape agrees with authenticating only the decoded
bytes. Execution must still use the retained tape when present. -/
theorem authenticate_erase (decode : Decoder) (spent : Output) (witness : List Bytes) :
    (authenticate decode spent witness).map Input.envelope =
      ReleaseHost.authenticateWith (fun item phys => (decode item phys).map Candidate.program)
        spent witness := by
  have erase : project (fun _ => true) decode =
      fun item phys => (decode item phys).map Candidate.program := by
    funext item phys
    unfold project
    cases decode item phys <;> rfl
  rw [← erase, ← authenticate_project _ rfl]
  cases authenticate decode spent witness <;> rfl

/-- Rejecting every scheduled input recovers resident verification. -/
theorem authenticate_resident (decode : Decoder) (spent : Output) (witness : List Bytes) :
    (do
      let input ← authenticate decode spent witness
      guard input.schedule.isNone
      return input.envelope) =
      ReleaseHost.authenticateWith (resident decode) spent witness :=
  authenticate_project Option.isNone rfl decode spent witness

private theorem unpack_shape {witness f} (ok : unpack witness = some f) :
    witness = [f.stream, f.item, 0xdb :: f.path] ++ f.annex.toList ∧
    (∀ a ∈ f.annex, a.head? = some 0x50) ∧ f.path.length % 32 = 0 ∧ f.path.length ≤ 4096 := by
  unfold unpack at ok
  split at ok <;> try contradiction
  rename_i last tail rev
  split at ok <;> try contradiction
  rename_i _ annex parts
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i path
  simp [guard, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨aligned, bounded⟩, rfl⟩ := ok
  have orig := congrArg List.reverse rev
  rw [List.reverse_reverse] at orig
  rw [orig]
  split at parts
  · rename_i isAnnex
    simp at parts isAnnex
    obtain ⟨rfl, rfl⟩ := parts
    simp [isAnnex, aligned, bounded]
  · simp at parts
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := parts
    simp [aligned, bounded]

/-- Success identifies the exact transmitted item and Merkle path.
The witness size includes the annex, even when the leaf is decoded. -/
theorem authenticate_valid {decode spent witness input}
    (ok : authenticate decode spent witness = some input) :
    let e := input.envelope
    ∃ item path, witness = [e.stream, item, 0xdb :: path] ++ e.annex.toList ∧
      (∀ a ∈ e.annex, a.head? = some 0x50) ∧ path.length % 32 = 0 ∧ path.length ≤ 4096 ∧
      e.physical = witnessSize witness ∧ item.length ≤ e.physical ∧ e.physical ≤ Compute.blockLimit ∧
      e.leaf = leaf 0xda e.program ∧ committed spent 0xda path e.program ∧
      (∃ header rest, Compute.readHeader (e.program.map UInt8.toFin) = some (header, rest) ∧
        e.declared = header.declared) ∧
      ((e.program = item ∧ input.schedule = none) ∨
        (committed spent 0xda path item = false ∧
          decode ⟨item.toArray⟩ e.physical = some ⟨e.program, input.schedule⟩)) := by
  simp only [authenticate, finish, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨f, frame, c, resolved, e, ⟨⟨hdr, rest⟩, parsed, formed⟩, eq⟩ := ok
  cases formed
  cases eq
  obtain ⟨shape, annex, aligned, bound⟩ := unpack_shape frame
  obtain ⟨fits, cap, valid, choice⟩ := resolve_iff.mp resolved
  refine ⟨f.item, f.path, shape, annex, aligned, bound, rfl, fits, cap, rfl, valid,
    ⟨hdr, rest, parsed, rfl⟩, ?_⟩
  rcases choice with rfl | ⟨_, miss, _, decoded⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨miss, decoded⟩

/-- A tape cannot come from a caller or from a different valid
encoding of the same program. It accompanies the decoder's result
on the same physical item, after raw authentication failed. -/
theorem authenticate_scheduled {decode spent witness input tape}
    (ok : authenticate decode spent witness = some input) (paged : input.schedule = some tape) :
    let e := input.envelope
    ∃ item path, witness = [e.stream, item, 0xdb :: path] ++ e.annex.toList ∧
      committed spent 0xda path item = false ∧ committed spent 0xda path e.program ∧
      decode ⟨item.toArray⟩ (witnessSize witness) = some ⟨e.program, some tape⟩ := by
  obtain ⟨item, path, shape, _, _, _, physical, _, _, _, valid, _, choice⟩ :=
    authenticate_valid ok
  rcases choice with ⟨_, raw⟩ | ⟨miss, decoded⟩
  · rw [raw] at paged
    contradiction
  · rw [paged, physical] at decoded
    exact ⟨item, path, shape, miss, valid, decoded⟩

theorem schedule_bounds {spent witness input tape}
    (ok : authenticate ZstdTransport.spec spent witness = some input)
    (paged : input.schedule = some tape) :
    let n := input.envelope.program.length
    131072 < n ∧ n ≤ 4000000 ∧ n ≤ 16 * witnessSize witness ∧
      tape.size = (Zstd.choiceBits n + 7) / 8 ∧ tape.size ≤ 1418 := by
  obtain ⟨_, _, _, _, _, decoded⟩ := authenticate_scheduled ok paged
  obtain ⟨_, cap, expansion, resident, sizes⟩ := spec_bounds decoded
  exact ⟨Nat.lt_of_not_ge (mt resident.mpr (by simp)), cap, expansion, sizes tape rfl⟩

end RegScript.ReleaseTransport
