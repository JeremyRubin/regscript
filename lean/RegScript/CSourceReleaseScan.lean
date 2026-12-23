import RegScript.ReleaseRepeatBounds
import RegScript.CSourceScanEngine
import RegScript.CSourceReleaseHeader
import RegScript.ReleaseRangeWalk

namespace RegScript.CSource.ReleaseScan
open Native Wire

def grammar (d : ReleaseControl.Directory) (definition : Option Nat) : Scan.Grammar where
  read := ReleaseRange.physical d definition
  part := ReleaseRange.scanPart d definition
  empty := ReleaseRange.scanPart_nil d definition
  parts := ReleaseRange.partition d definition
  next := ReleaseRange.scanPart_cons d definition

/-- Read directly at an absolute cursor and project its consumed operand range.
Routine and main scans both propagate the first marker. -/
def read (d : ReleaseControl.Directory) (definition : Option Nat) (loops : Nat)
    (mem : Bytes) (r : Reader) : Option Frame := do
  let (h, afterHeader) ← Reader.byte? mem r
  let f ← ReleaseHeader.operands d definition loops h mem afterHeader
  return f.physical (afterHeader.unread mem)

theorem read_eq (d : ReleaseControl.Directory) (definition : Option Nat) (loops : Nat)
    {r : Reader} {mem : Bytes} {max : Nat}
    (live : r.Live mem max) (narrow : max < 2^32) :
    read d definition loops mem r =
      match r.unread mem with
      | [] => none
      | h::tail => ReleaseRange.physical d definition loops h tail := by
  unfold read
  rw [PolicyRead.byte_step live]
  cases bytes : r.unread mem with
  | nil => rfl
  | cons h tail =>
    have one : 1 ≤ r.len-r.pos := by rw [← Reader.unread_length live, bytes]; simp
    have suffix : (r.skip 1).unread mem = tail := by rw [Reader.unread_skip, bytes]; rfl
    simp only [List.head?_cons, Option.map_some, bind, Option.bind_some,
      ReleaseHeader.operands_eq d definition loops (Reader.skip_live live one) narrow h, suffix]
    unfold ReleaseRange.physical
    cases ReleaseControl.frame d definition loops h tail with
    | none => rfl
    | some f => cases f with
      | special => rfl
      | ordinary f => cases f <;> rfl

private theorem bounded_body (d : ReleaseControl.Directory) (definition : Option Nat)
    {n h tail count body rest}
    (ok : (grammar d definition).read n h tail = some (.loop count body rest)) : body.length < 256 := by
  change (ReleaseControl.frame d definition n h tail).map _ = some _ at ok
  obtain ⟨f,raw,same⟩ := Option.map_eq_some_iff.mp ok
  cases f with
  | special => cases same
  | ordinary f => cases f <;> cases same; exact ReleaseControl.loop_bytes _ _ _ _ _ _ _ _ raw

def decoder (d : ReleaseControl.Directory) (definition : Option Nat) : ScanEngine.Decoder :=
  ⟨grammar d definition, read d definition, read_eq d definition, bounded_body d definition⟩

theorem root_part (d : ReleaseControl.Directory) (definition : Option Nat) (wire : Bytes) :
    ((grammar d definition).part 0 0 wire) =
      ReleaseRange.status (ReleaseControl.scan d definition wire).status := by
  change ReleaseRange.scanFuel d definition wire.length 0 0 wire = _
  rw [ReleaseRange.scanFuel_eq, ReleaseControl.scanBytes_eq d definition wire.length ⟨0,0⟩ 0 wire []]
  rfl

/-- Running the imported do/while with either header mode starts from arbitrary
scratch cells and returns the release scanner status in both modes.
A definition uses a separate while wrapper to record its depth maxima. -/
theorem callsWalk (d : ReleaseControl.Directory) (definition : Option Nat) (wire : Bytes)
    (scratch : Driver.Scratch) (m : μ) (size : wire.length ≤ 4000000) :
    ∃ raw t, Walk.Returned (ScanEngine.step (decoder d definition) wire) (Walk.start wire scratch m)
      (Driver.scanTag raw, t) ∧ t.payload = m ∧
      raw = ReleaseRange.status (ReleaseControl.scan d definition wire).status := by
  obtain ⟨t, walk, keep⟩ := ScanEngine.callsWalk (decoder d definition) wire scratch m size
  exact ⟨_, t, walk, keep, root_part d definition wire⟩

end RegScript.CSource.ReleaseScan
