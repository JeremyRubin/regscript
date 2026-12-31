import RegScript.CSource.Physical.ActiveHeader
import RegScript.CSource.Batch.Preflight

namespace RegScript.CSource.Physical.ActiveWalk
open ReleaseControl (Directory)
open ReleaseDirectory (Admission scanRows)
open DeclaredBody (Def)

/-- Structural mode shares the absolute program cursor with rs_walk_step.
Only the unread portion of the current range is available to a header. -/
def read (d : Directory) (defn : Option Nat) (loops : Nat) (wire : Bytes)
    (r : Reader) : Option Wire.Frame := do
  let (h,after) ← Reader.byte? wire r
  let tail := after.unread wire
  let f ← activeReader d defn loops h tail
  return f.physical tail

def source : ReleaseScan.Source where
  decode := Extensions.reader
  laws := inferInstance
  read := read
  agrees := by
    intro d defn loops r wire max live narrow
    rw [read,PolicyRead.byte_step live]
    cases bytes : r.unread wire with
    | nil => rfl
    | cons h tail =>
      have len := Reader.unread_length live
      rw [bytes,List.length_cons] at len
      have small : tail.length < 2^32 := by have := live.fits; omega
      have after : (r.skip 1).unread wire = tail := by rw [Reader.unread_skip,bytes]; rfl
      simp only [List.head?_cons,Option.map_some,bind,Option.bind_some,after,
        activeReader_eq d defn loops h tail small,ReleaseRange.physical]
      cases Extensions.reader d defn loops h tail <;> rfl

/-- Proof-only table retaining the successful scan of each actual span.
The driver stores just its start, bytes and measured depth peaks. -/
def checked (d : Directory) (left : Nat) :=
  scanRows (fun b => ReleaseReplay.definition d b Extensions.reader)
    (fun b => ReleaseDirectory.routineMarker d b Extensions.reader)
    d left (d.starts.2.zip d.routines)

theorem checked_eq (d : Directory) (left : Nat) :
    (checked d left).map (Admission.map ReleaseReplay.Definition.summary) =
      (ReleaseControl.definitionsUsing Extensions.reader d).map (Admission.ofDefinitions d left) := by
  rw [checked,ReleaseControl.definitionsUsing,← ReleaseDirectory.scanRows_eq _ _ _ Extensions.reader]
  exact ReleaseDirectory.scanRows_map _ _ _ _ _ _ _ _
    (fun b _ => ReleaseReplay.project d b Extensions.reader) (fun _ _ => rfl)

theorem native_rows (scratch : Driver.Scratch) {d : Directory} {program : Bytes} {cost : Nat}
    (parsed : ReleaseDirectory.parse program = some (d,cost))
    (size : program.length ≤ 4000000) (left : Nat) :
    scanRows (fun b => DeclaredBody.definition scratch d b source)
      (fun b => DeclaredBody.marker scratch d b source) d left (d.starts.2.zip d.routines) =
    (checked d left).map (Admission.map Def.ofChecked) := by
  have bound := DeclaredBody.body_bound parsed size
  symm
  exact ReleaseDirectory.scanRows_map _ _ _ _ _ _ _ _
    (fun b h => (DeclaredBody.definition_eq scratch d b (bound b h) source).symm)
    (fun b h => (DeclaredBody.marker_eq scratch d b (bound b h) source).symm)

theorem bounded {d : Directory} {program : Bytes} {cost left : Nat}
    (parsed : ReleaseDirectory.parse program = some (d,cost))
    (size : program.length ≤ 4000000)
    {a : ReleaseDirectory.Scanned (ReleaseReplay.Definition d Extensions.reader)}
    (rows : checked d left = some (.ready a)) :
    ∀ defn ∈ a.summaries, defn.bytes.length ≤ 4000000 := by
  have bound := DeclaredBody.body_bound parsed size
  unfold checked at rows
  generalize d.starts.2.zip d.routines = spans at rows bound
  induction spans generalizing a with
  | nil => cases rows; simp
  | cons b bs ih =>
    rw [scanRows] at rows
    split at rows
    · split at rows <;> cases rows
    · rename_i row found
      obtain ⟨rest,done_,same⟩ := Option.map_eq_some_iff.mp rows
      cases rest with
      | marker => cases same
      | ready tail =>
        cases same
        intro v mem
        rcases List.mem_cons.mp mem with rfl | mem
        · unfold ReleaseReplay.definition at found
          split at found <;> cases found
          exact bound b (by simp)
        · exact ih done_ (fun x h => bound x (List.mem_cons_of_mem _ h)) v mem

end RegScript.CSource.Physical.ActiveWalk
