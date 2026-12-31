import RegScript.ReleaseSlice
import RegScript.ExecutionBatch
import RegScript.ReleaseReplay
import RegScript.ReleaseControl.Admission

namespace RegScript.ExecutionReads
open ReleaseControl
open ReleaseReplay (Action)

abbrev Invoke (σ : Type) := List Nat → Nat → Nat → σ → Run σ

/-- Only the IF lengths and selector are read before choosing an arm.
REPEAT consumes the opcode, bound and length once per entry. -/
def width (tail : Bytes) : Frame → Nat
  | .special _ rest => 1 + tail.length - rest.length
  | .ordinary (.op args _) => 1 + args.length
  | .ordinary (.loop ..) => 3
  | .ordinary (.branch _ n ..) => n
  | .ordinary .success => 0

/-- Read the entire instruction before following its absolute PROGRAM
reference. A routine's base applies only to the instruction address. -/
def fetch (start n : Nat) (h : UInt8) (ords : List Nat) (f : Frame) : Run Unit := do
  read start n
  if let .ordinary (.op args _) := f then
    if let some (offset,len) := ReleaseSliceFields.programRead h args ords.head? then
      read offset len

theorem fetch_projects (start n : Nat) (h : UInt8) (ords : List Nat) (f : Frame) :
    Projects (fetch start n h ords f) (some ()) := by
  unfold fetch
  apply Projects.bind (Projects.step _ _) (y := fun _ => some ())
  intro _ _
  split
  · split
    · exact Projects.step _ _
    · exact Projects.ret _
  · exact Projects.ret _

def enter (d : Directory) (base : Nat) (e : Effects σ)
    (plain : ReleaseControl.Invoke σ) (call : Invoke σ) (ords : List Nat) (ifs pos : Nat) (h : UInt8) (tail : Bytes)
    (s : σ) (f : Frame) : Run (Action σ) :=
  let start := base + pos
  let n := width tail f
  match f with
  | .special (.batch _) _ => do
    let paid ← original (e.debit 1 s)
    let u ← batch (callEffects e plain ords ifs) (call ords ifs)
      (arities d) d.cursorBanks start tail (e.dispatch paid)
    return .atom u
  | .special (.call direct) _ => do
    read start n
    let paid ← original (e.debit 1 s)
    let saved := e.dispatch paid
    let working ← original (ReleaseBatch.loadArgs (callEffects e plain ords ifs)
      direct.banks direct.target.arguments 0 saved)
    let result ← call ords ifs direct.target.id working
    let final := match direct.restore with
      | none => result
      | some mask => e.restore mask saved result
    return .atom final
  | _ => do
    fetch start n h ords f
    original (ReleaseReplay.enter e plain ords ifs pos h s f)

variable {e : Effects σ}
  {call : Invoke σ} {plain : ReleaseControl.Invoke σ}

/-- BATCH records must be decoded before their callees. A reader that
assigns new ordinary instructions still has to preserve this layout. -/
def BatchWire (reader : FrameReader) : Prop :=
  ∀ d definition loops h tail rest b,
    reader d definition loops h tail = some (.special (.batch b) rest) →
    ReleaseBatch.read (arities d) d.cursorBanks (callMarker d definition) tail =
      some (.parsed b rest)

theorem enter_projects {reader : FrameReader} (wire : BatchWire reader)
    (calls : ∀ os i id st, Projects (call os i id st) (plain os i id st))
    (d : Directory) (base : Nat) (ords : List Nat) (ifs pos : Nat) (h : UInt8) (tail : Bytes)
    (s : σ) (f : Frame) (definition : Option Nat) (loops : Nat)
    (parsed : reader d definition loops h tail = some f) :
    Projects (enter d base e plain call ords ifs pos h tail s f)
      (ReleaseReplay.enter e plain ords ifs pos h s f) := by
  cases f with
  | ordinary fr =>
    apply Projects.bind (fetch_projects _ _ _ _ _) (y := fun _ => _)
    exact fun _ _ => .lift _
  | special a rest =>
    cases a with
    | ordinary | bank =>
      apply Projects.bind (fetch_projects _ _ _ _ _) (y := fun _ => _)
      exact fun _ _ => .lift _
    | call direct =>
      apply Projects.bind (Projects.step _ _) (y := fun _ => _)
      intro _ _
      simp only [runAtom,runDirect,bind,Option.bind_assoc]
      refine Projects.bind (Projects.lift _) ?_
      intro paid _
      refine Projects.bind (Projects.lift _) ?_
      intro working _
      exact (calls _ _ _ _).bind (fun _ _ => .ret _)
    | batch b =>
      have got := wire d definition loops h tail rest b parsed
      refine Projects.bind (Projects.lift _) ?_
      intro paid _
      refine Projects.bind (batch_projects (e := callEffects e plain ords ifs)
        (call := call ords ifs) (calls ords ifs) _ _ _ _ _ _ _ _ got) ?_
      exact fun _ _ => .ret _

/-- Each borrowed range retains its absolute program base. The VM
rebases local instruction offsets using the directory. -/
def range (base : Nat) (d : Directory) (definition : Option Nat) (e : Effects σ)
    (plain : ReleaseControl.Invoke σ) (call : Invoke σ) :
    Nat → Nat → Depth → Bytes → List Nat → Nat → σ → optParam FrameReader frame → Run σ
  | _, _, _, [], _, _, s, _ => pure s
  | 0, _, _, _::_, _, _, _, _ => original none
  | fuel+1, pos, depth, h::tail, ords, ifs, s, reader => do
    let f ← original (reader d definition depth.loops h tail)
    let action ← enter d base e plain call ords ifs pos h tail s f
    match f, action with
    | .special _ rest, .atom u =>
      range base d definition e plain call fuel (pos+1+tail.length-rest.length) depth rest ords ifs u reader
    | .ordinary (.op args rest), .atom u =>
      range base d definition e plain call fuel (pos+1+args.length) depth rest ords ifs u reader
    | .ordinary (.loop last body rest), .loop u =>
      let inner := {depth with loops := depth.loops+1}
      let v ← (List.range (last.toNat+1)).foldlM (fun st ord =>
        range base d definition e plain call fuel (pos+3) inner body (ord::ords) ifs st reader) u
      range base d definition e plain call fuel (pos+3+body.length) depth rest ords ifs v reader
    | .ordinary (.branch _ n yes no rest), .branch truth u =>
      let inner := {depth with branches := depth.branches+1}
      let v ← if truth then range base d definition e plain call fuel (pos+n) inner yes ords (ifs+1) u reader
        else range base d definition e plain call fuel (pos+n+yes.length) inner no ords (ifs+1) u reader
      range base d definition e plain call fuel (pos+n+yes.length+no.length) depth rest ords ifs v reader
    | _,_ => original none

theorem range_projects {reader : FrameReader} (batch : BatchWire reader)
    (calls : ∀ os i id st, Projects (call os i id st) (plain os i id st))
    (base : Nat) (d : Directory) (definition : Option Nat) (fuel pos : Nat)
    (depth : Depth) (wire : Bytes) (ords : List Nat) (ifs : Nat) (s : σ) :
    Projects (range base d definition e plain call fuel pos depth wire ords ifs s reader)
      (ReleaseReplay.range d definition e plain fuel pos depth wire ords ifs s reader) := by
  induction fuel generalizing pos depth wire ords ifs s with
  | zero => cases wire <;> first | exact .ret _ | exact .lift _
  | succ fuel ih =>
    cases wire with
    | nil => exact .ret _
    | cons h tail =>
      rw [range, ReleaseReplay.range]
      refine Projects.bind (Projects.lift _) ?_
      intro f parsed
      refine Projects.bind (enter_projects batch calls _ _ _ _ _ _ _ _ _ _ _ parsed) ?_
      intro a _
      cases f with
      | special =>
        cases a <;> first | exact ih _ _ _ _ _ _ | exact .lift _
      | ordinary fr =>
        cases fr <;> cases a <;> first | exact .lift _ | exact ih _ _ _ _ _ _ | skip
        · exact Projects.bind (Projects.fold (fun _ _ => ih _ _ _ _ _ _) _ _)
            (fun _ _ => ih _ _ _ _ _ _)
        · rename_i truth _ _
          cases truth <;> exact Projects.bind (ih _ _ _ _ _ _) (fun _ _ => ih _ _ _ _ _ _)

end RegScript.ExecutionReads
