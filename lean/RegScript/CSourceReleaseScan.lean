import RegScript.ReleaseRepeatBounds
import RegScript.CSourceScanEngine
import RegScript.CSourceReleaseHeader
import RegScript.CSource.ReleaseScanGrammar

namespace RegScript.CSource.ReleaseScan
open Native Wire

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
      | h::tail => ReleaseRange.physical ReleaseControl.frame d definition loops h tail := by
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

/-- A source scanner reads from the borrowed absolute cursor. Its logical
frame reader describes precisely the observed unread suffix. -/
structure Source where
  decode : ReleaseControl.FrameReader
  laws : ReleaseControl.FrameGrammar decode
  read : ReleaseControl.Directory → Option Nat → Nat → Bytes → Reader → Option Frame
  agrees : ∀ d definition loops {r : Reader} {mem : Bytes} {max : Nat},
    r.Live mem max → max < 2^32 →
      read d definition loops mem r =
        match r.unread mem with
        | [] => none
        | h::tail => ReleaseRange.physical decode d definition loops h tail

attribute [instance] Source.laws

def standard : Source := ⟨ReleaseControl.frame,inferInstance,read,read_eq⟩

private theorem bounded_body (source : Source) (d : ReleaseControl.Directory) (definition : Option Nat)
    {n h tail count body rest}
    (ok : (grammar source.decode d definition).read n h tail = some (.loop count body rest)) : body.length < 256 := by
  change (source.decode d definition n h tail).map _ = some _ at ok
  obtain ⟨f,raw,same⟩ := Option.map_eq_some_iff.mp ok
  cases f with
  | special => cases same
  | ordinary f => cases f <;> cases same; exact ReleaseControl.FrameGrammar.loop (read := source.decode) _ _ _ _ _ _ _ _ raw

def decoder (d : ReleaseControl.Directory) (definition : Option Nat)
    (source : Source := standard) : ScanEngine.Decoder :=
  ⟨grammar source.decode d definition, source.read d definition, source.agrees d definition,
    bounded_body source d definition⟩

/-- Running the imported do/while with either header mode starts from arbitrary
scratch cells and returns the release scanner status in both modes.
A definition uses a separate while wrapper to record its depth maxima. -/
theorem callsWalk (d : ReleaseControl.Directory) (definition : Option Nat) (wire : Bytes)
    (scratch : Driver.Scratch) (m : μ) (size : wire.length ≤ 4000000) (source : Source := standard) :
    ∃ raw t, Walk.Returned (ScanEngine.step (decoder d definition source) wire) (Walk.start wire scratch m)
      (Driver.scanTag raw, t) ∧ t.payload = m ∧
      raw = ReleaseRange.status (ReleaseControl.scan d definition wire source.decode).status := by
  obtain ⟨t, walk, keep⟩ := ScanEngine.callsWalk (decoder d definition source) wire scratch m size
  exact ⟨_, t, walk, keep, root_part source.decode d definition wire⟩

end RegScript.CSource.ReleaseScan
