import RegScript.Nano.Admission.Envelope
import RegScript.Nano.Scan.Window
import RegScript.Nano.Control.Frame

namespace RegScript.NanoBase.EnvelopeScan
open Std.Tactic.BVDecide CompiledEnvelope CompiledScan ShaMessage

private def offset (w : Sizes) (start : Nat) := 8*(w 0+w 3+33+start)

/-- Authenticate the witness and scan a bounded interval of the selected
program. The selected program includes its directory and header. -/
def body (annex : Bool) (w : Sizes) (start count : Nat) (depth : ReleaseControl.Depth) :=
  ScanWindow.body (circuit annex w) (offset w start) count depth

private def inside (start count : Nat) (e : ReleaseHost.Envelope) (status : Result) :=
  if start+count ≤ e.program.length then some (e,status) else none

def observe (annex : Bool) (w : Sizes) (start count : Nat) (depth : ReleaseControl.Depth)
    (f : Frame ((circuit annex w).size + Interval.rows count depth*8)) : Option (ReleaseHost.Envelope × Result) :=
  let (v,status) := ScanWindow.output (circuit annex w) count depth f
  (read annex w (payload (InputFields.field w)).length v).bind fun e => inside start count e status

private theorem span (annex : Bool) (w : Sizes) (total : Nat) (v : BitVec (1+(37+8*total)))
    (e : ReleaseHost.Envelope) (start count : Nat) (ok : read annex w total v = some e)
    (room : start+count ≤ e.program.length) :
    (ScanWindow.bytes v (offset w start) count).toList = (e.program.drop start).take count := by
  obtain ⟨len,selected⟩ := program_span _ _ _ _ _ ok
  let base := w 0+w 3+33
  change e.program = ((ByteOutput.read total (v.extractLsb' 0 (8*total))).drop base).take len at selected
  rw [selected] at room ⊢
  simp only [List.length_take, List.length_drop, ByteOutput.read, List.length_ofFn] at room
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop, ByteOutput.read, List.length_ofFn]
    omega
  · intro i li ri
    have small : i < count := by simpa using li
    have bound : 8*(base+(start+i))+8 ≤ 8*total := by omega
    simp only [List.getElem_take, List.getElem_drop, ByteOutput.read, List.getElem_ofFn,
      ScanWindow.bytes, Vector.getElem_toList, Vector.getElem_ofFn]
    apply UInt8.toBitVec_inj.mp
    change v.extractLsb' (8*(base+start)+8*i) 8 =
      (v.extractLsb' 0 (8*total)).extractLsb' (8*(base+(start+i))) 8
    rw [BitVec.extractLsb'_extractLsb'_of_le bound]
    congr 1
    omega

/-- For every well-framed input or rejected witness the single body
returns exactly the envelope and the classification of its selected
program interval. Reads past an authenticated program's end reject. -/
theorem body_eq (annex : Bool) (vs : Fields UInt8) (start count : Nat) (depth : ReleaseControl.Depth) :
    let w := fun i => (vs i).length
    let a := assignment (InputFields.bytes vs)
    (run (body annex w start count depth) (ScanWindow.input (circuit annex w) count depth a)).map
      (observe annex w start count depth) =
    some ((spec annex w vs).bind fun e =>
      inside start count e (Interval.scan ((e.program.drop start).take count) depth)) := by
  let w := fun i => (vs i).length
  let a := assignment (InputFields.bytes vs)
  let expr := CompiledEnvelope.output annex w (InputFields.field w)
  let v := expr.eval a
  let total := (payload (InputFields.field w)).length
  let combine := fun (pair : BitVec (1+(37+8*total)) × Result) =>
    (read annex w total pair.1).bind fun e => inside start count e pair.2
  have outputResult := ScanWindow.body_eq expr (offset w start) count depth a
  change (run (body annex w start count depth) (ScanWindow.input (circuit annex w) count depth a)).map
    (combine ∘ ScanWindow.output (circuit annex w) count depth) = _
  change (run (body annex w start count depth) (ScanWindow.input (circuit annex w) count depth a)).map
    (ScanWindow.output (circuit annex w) count depth) = some (v,Interval.scan
      (ScanWindow.bytes v (offset w start) count).toList depth) at outputResult
  rw [← Option.map_map, outputResult, Option.map_some]
  have matched : read annex w total v = spec annex w vs := output_eq annex vs
  change some ((read annex w total v).bind fun e =>
    inside start count e (Interval.scan (ScanWindow.bytes v (offset w start) count).toList depth)) = _
  rw [← matched]
  cases ok : read annex w total v with
  | none => rfl
  | some e =>
    simp only [Option.bind_some]
    by_cases room : start+count ≤ e.program.length
    · rw [span _ _ _ _ _ _ _ ok room]
    · simp [inside,room]

/-- Explicit gate execution shares the producer graph between the loader,
program and output projection. Only the interval bounds and field widths
select the program. -/
def evaluate (annex : Bool) (vs : Fields UInt8) (start count : Nat) (depth : ReleaseControl.Depth) :=
  let w := fun i => (vs i).length
  let p := circuit annex w
  let f := ScanWindow.input p count depth (assignment (InputFields.bytes vs))
  let q := ScanWindow.body p (offset w start) count depth
  ((runVector q (Vector.ofFn f)).bind fun last =>
    let (v,status) := ScanWindow.output p count depth (readVector last)
    (read annex w (payload (InputFields.field w)).length v).bind fun e => inside start count e status)

theorem evaluate_eq (annex : Bool) (vs : Fields UInt8) (start count : Nat) (depth : ReleaseControl.Depth) :
    evaluate annex vs start count depth = (CompiledEnvelope.evaluate annex vs).bind fun e =>
      inside start count e (Interval.scan ((e.program.drop start).take count) depth) := by
  let w := fun i => (vs i).length
  let f := ScanWindow.input (circuit annex w) count depth (assignment (InputFields.bytes vs))
  let q := body annex w start count depth
  let obs := observe annex w start count depth
  have h := body_eq annex vs start count depth
  change (run q f).map obs = _ at h
  rw [← show readVector (Vector.ofFn f) = f by funext i; simp [readVector], ← runVector_eq] at h
  rw [CompiledEnvelope.evaluate_eq]
  change (runVector q (Vector.ofFn f)).bind (obs ∘ readVector) = _
  cases done : runVector q (Vector.ofFn f) <;> simpa [done, Function.comp_def] using congrArg Option.join h

private def presented (dec : ReleaseHost.Decoder) (spent : Host.Output) (stream item control : Bytes)
    (annex : Option Bytes) (start count : Nat) (depth : ReleaseControl.Depth) :=
  let n := Host.witnessSize ([stream,item,control]++annex.toList)
  evaluate annex.isSome (fields stream item control annex spent.script (dec ⟨item.toArray⟩ n)) start count depth

def authenticate (dec : ReleaseHost.Decoder) (spent : Host.Output) (w : List Bytes)
    (start count : Nat) (depth : ReleaseControl.Depth) :=
  match w.reverse with
  | [control,item,stream] => presented dec spent stream item control none start count depth
  | [annex,control,item,stream] => presented dec spent stream item control (some annex) start count depth
  | _ => none

theorem authenticate_eq (dec : ReleaseHost.Decoder) (spent : Host.Output) (w : List Bytes)
    (start count : Nat) (depth : ReleaseControl.Depth) :
    authenticate dec spent w start count depth = (ReleaseHost.authenticateUsing Hash.sha256 dec spent w).bind
      fun e => inside start count e (Interval.scan ((e.program.drop start).take count) depth) := by
  rw [← CompiledEnvelope.authenticate_eq]
  unfold authenticate CompiledEnvelope.authenticate
  rcases w.reverse with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩
  all_goals first | rfl | (dsimp only [presented]; exact evaluate_eq ..)

end RegScript.NanoBase.EnvelopeScan
