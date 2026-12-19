import RegScript.ExecutionBatch
import RegScript.CSourceReleaseExecHeader

namespace RegScript.ExecutionReads
open ReleaseControl
open ReleaseReplay (Action)

abbrev Invoke (σ : Type) := List Nat → Nat → Nat → σ → Run σ

private def batchEffects (e : Effects σ) (plain : ReleaseControl.Invoke σ)
    (ords : List Nat) (ifs : Nat) : ReleaseBatch.Effects σ :=
  {debit := e.debit, peek := e.peek, write := e.write, dispatch := e.dispatch,
   call := fun id ord => plain (ord :: ords) ifs id}

/-- Only the IF lengths and selector are read before choosing an arm.
REPEAT consumes the opcode, bound and length once per entry. -/
def width (tail : Bytes) : Frame → Nat
  | .special _ rest => 1 + tail.length - rest.length
  | .ordinary (.op args _) => 1 + args.length
  | .ordinary (.loop ..) => 3
  | .ordinary (.branch _ n ..) => n
  | .ordinary .success => 0

def enter (watch : Reader) (d : Directory) (base : Nat) (e : Effects σ)
    (plain : ReleaseControl.Invoke σ) (call : Invoke σ) (ords : List Nat) (ifs pos : Nat) (h : UInt8) (tail : Bytes)
    (s : σ) (f : Frame) : Run (Action σ) :=
  let start := base + pos
  let n := width tail f
  match f with
  | .special (.batch _) _ => do
    let paid ← original (e.debit 1 s)
    let services := batchEffects e plain ords ifs
    let u ← batch watch services (fun id ord => call (ord::ords) ifs id)
      d.routines.length start n (tail.drop 1) (e.dispatch paid)
    return .atom u
  | .special (.call id) _ => do
    read watch start n
    let paid ← original (e.debit 1 s)
    return .atom (← call ords ifs id (e.dispatch paid))
  | _ => do
    read watch start n
    original (ReleaseReplay.enter e plain ords ifs pos h s f)

variable {watch : Reader} {fail : Prop} {e : Effects σ}
  {call : Invoke σ} {plain : ReleaseControl.Invoke σ}

theorem enter_projects (ok : Reads fail watch)
    (calls : ∀ os i id st, Projects fail (call os i id st) (plain os i id st))
    (d : Directory) (base : Nat) (ords : List Nat) (ifs pos : Nat) (h : UInt8) (tail : Bytes)
    (s : σ) (f : Frame) (definition : Bool) (loops : Nat)
    (parsed : frame d definition loops h tail = some f) :
    Projects fail (enter watch d base e plain call ords ifs pos h tail s f)
      (ReleaseReplay.enter e plain ords ifs pos h s f) := by
  cases f with
  | ordinary fr =>
    cases fr <;>
      (apply Projects.bind (ok.step _ _) (y := fun _ => _)
       exact fun _ _ => .lift _)
  | special a rest =>
    cases a with
    | ordinary | bank =>
      apply Projects.bind (ok.step _ _) (y := fun _ => _)
      exact fun _ _ => .lift _
    | call id =>
      apply Projects.bind (ok.step _ _) (y := fun _ => _)
      intro _ _
      refine Projects.bind (Projects.lift _) ?_
      intro paid _
      exact (calls _ _ _ _).bind (fun _ _ => .ret _)
    | batch b =>
      have got := CSource.ReleaseExecHeader.batch_wire d definition loops h tail rest b parsed
      refine Projects.bind (Projects.lift _) ?_
      intro paid _
      refine Projects.bind (batch_projects ok (e := batchEffects e plain ords ifs)
        (call := fun id ord => call (ord::ords) ifs id)
        (fun _ _ _ => calls _ _ _ _) _ _ _ _ _ _ _ _ _ got) ?_
      exact fun _ _ => .ret _

/-- Each borrowed range retains its absolute program base. Relative
offsets still go to the VM and keep SIGSITE numbering unchanged. -/
def range (watch : Reader) (base : Nat) (d : Directory) (definition : Bool) (e : Effects σ)
    (plain : ReleaseControl.Invoke σ) (call : Invoke σ) :
    Nat → Nat → Depth → Bytes → List Nat → Nat → σ → Run σ
  | _, _, _, [], _, _, s => pure s
  | 0, _, _, _::_, _, _, _ => original none
  | fuel+1, pos, depth, h::tail, ords, ifs, s => do
    let f ← original (frame d definition depth.loops h tail)
    let action ← enter watch d base e plain call ords ifs pos h tail s f
    match f, action with
    | .special _ rest, .atom u =>
      range watch base d definition e plain call fuel (pos+1+tail.length-rest.length) depth rest ords ifs u
    | .ordinary (.op args rest), .atom u =>
      range watch base d definition e plain call fuel (pos+1+args.length) depth rest ords ifs u
    | .ordinary (.loop last body rest), .loop u =>
      let inner := {depth with loops := depth.loops+1}
      let v ← (List.range (last.toNat+1)).foldlM (fun st ord =>
        range watch base d definition e plain call fuel (pos+3) inner body (ord::ords) ifs st) u
      range watch base d definition e plain call fuel (pos+3+body.length) depth rest ords ifs v
    | .ordinary (.branch _ n yes no rest), .branch truth u =>
      let inner := {depth with branches := depth.branches+1}
      let v ← if truth then range watch base d definition e plain call fuel (pos+n) inner yes ords (ifs+1) u
        else range watch base d definition e plain call fuel (pos+n+yes.length) inner no ords (ifs+1) u
      range watch base d definition e plain call fuel (pos+n+yes.length+no.length) depth rest ords ifs v
    | _,_ => original none


theorem range_projects (ok : Reads fail watch)
    (calls : ∀ os i id st, Projects fail (call os i id st) (plain os i id st))
    (base : Nat) (d : Directory) (definition : Bool) (fuel pos : Nat)
    (depth : Depth) (wire : Bytes) (ords : List Nat) (ifs : Nat) (s : σ) :
    Projects fail (range watch base d definition e plain call fuel pos depth wire ords ifs s)
      (ReleaseReplay.range d definition e plain fuel pos depth wire ords ifs s) := by
  induction fuel generalizing pos depth wire ords ifs s with
  | zero => cases wire <;> first | exact .ret _ | exact .lift _
  | succ fuel ih =>
    cases wire with
    | nil => exact .ret _
    | cons h tail =>
      rw [range, ReleaseReplay.range]
      refine Projects.bind (Projects.lift _) ?_
      intro f parsed
      refine Projects.bind (enter_projects ok calls _ _ _ _ _ _ _ _ _ _ _ parsed) ?_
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
