import RegScript.ScheduleLayouts

/-! An optional, syntax-directed certificate for execution within 56 pages.
The active frame parser supplies instruction operands and branch lengths.
The certificate covers both arms and all loop visits regardless of the host
or input. Calls are outside this particular sufficient condition. -/
namespace RegScript.ScheduleFootprint

open ReleaseControl ExecutionReads

structure Layout where
  size : Nat
  pages : List Nat

namespace Layout
variable {l : Layout}

/-- Offsets use the decoded program as their origin, including its directory. -/
def covers (l : Layout) (pos len : Nat) : Bool :=
  (offsets [(pos, len)]).all fun x => x < l.size && l.pages.contains (x / 2048)

private def slices (l : Layout) (h : UInt8) (args : Bytes) (active : List (Option Nat)) : Bool :=
  active.all fun ord =>
    match ReleaseSliceFields.programRead h args ord with
    | none => true
    | some (start,n) => l.covers start n

private theorem slice {h : UInt8} {args : Bytes} {active : List (Option Nat)}
    {ord : Option Nat} {start n : Nat} (ok : l.slices h args active)
    (member : ord ∈ active)
    (source : ReleaseSliceFields.programRead h args ord = some (start,n)) : l.covers start n := by
  have := List.all_eq_true.mp ok ord member
  simpa only [source] using this

/-- Check main and all possible PROGRAM sources. A loop body is visited
once. A nested loop replaces the list of active ordinals, avoiding a
product of iteration counts. Uncalled routine bodies can supply data. -/
def fits (l : Layout) (base : Nat) (d : Directory) :
    Nat → Nat → Depth → Bytes → List (Option Nat) → Bool
  | _, _, _, [], _ => true
  | 0, _, _, _ :: _, _ => false
  | fuel+1, pos, depth, h :: tail, active =>
    match Extensions.reader d none depth.loops h tail with
    | none => false
    | some f => l.covers (base + pos) (width tail f) &&
      match f with
      | .ordinary (.op args rest) =>
        l.slices h args active && l.fits base d fuel (pos+1+args.length) depth rest active
      | .special (.bank ..) rest | .special (.ordinary ..) rest =>
        l.fits base d fuel (pos+1+tail.length-rest.length) depth rest active
      | .ordinary (.loop last body rest) =>
        l.fits base d fuel (pos+3) {depth with loops := depth.loops+1} body
          ((List.range (last.toNat+1)).map some) &&
        l.fits base d fuel (pos+3+body.length) depth rest active
      | .ordinary (.branch _ n yes no rest) =>
        let inner := {depth with branches := depth.branches+1}
        l.fits base d fuel (pos+n) inner yes active &&
        l.fits base d fuel (pos+n+yes.length) inner no active &&
        l.fits base d fuel (pos+n+yes.length+no.length) depth rest active
      | _ => false

/-- As in Projects, a reader cannot change the path. Here the witness
also carries an explicit bound on every position read. -/
private def Within (l : Layout) (tracked : Run α) : Prop :=
  ∃ (plain : Option α) (fields : Fields),
    (∀ x ∈ offsets fields, x < l.size ∧ x / 2048 ∈ l.pages) ∧
    ∀ watch f, tracked watch f =
      plain.bind fun a => (replayFields watch f fields).map (a, ·)

private theorem Within.ret (v : α) : l.Within (pure v) := ⟨some v, [], by simp [offsets], fun _ _ => rfl⟩

private theorem Within.lift (x : Option α) : l.Within (original x) := by
  refine ⟨x, [], by simp [offsets], fun _ _ => ?_⟩
  cases x <;> rfl

private theorem Within.step {pos len : Nat} (ok : l.covers pos len) : l.Within (read pos len) := by
  simp [covers] at ok
  refine ⟨some (), [(pos,len)], ?_, fun w f => ?_⟩
  · simpa using ok
  simp [ExecutionReads.read, replayFields]

private theorem Within.bind {t : Run α} {u : α → Run β}
    (first : l.Within t) (more : ∀ a, l.Within (u a)) : l.Within (t >>= u) := by
  obtain ⟨x, xs, bounds, first⟩ := first
  cases x with
  | none =>
    refine ⟨none, [], by simp [offsets], fun w f => ?_⟩
    change ((t w f).bind fun r => u r.1 w r.2) = none
    rw [first]
    rfl
  | some a =>
    obtain ⟨y, ys, bounds', next⟩ := more a
    refine ⟨y, xs ++ ys, ?_, fun w f => ?_⟩
    · rw [offsets, List.flatMap_append, List.forall_mem_append]; exact ⟨bounds, bounds'⟩
    have append : replayFields w f (xs ++ ys) =
        (replayFields w f xs).bind (fun g => replayFields w g ys) := by
      simp only [replayFields, List.foldlM_append, Option.bind_eq_bind]
    change ((t w f).bind fun r => u r.1 w r.2) =
      y.bind fun b => (replayFields w f (xs ++ ys)).map (b, ·)
    rw [first, append]
    cases replayFields w f xs with
    | none => cases y <;> rfl
    | some g => exact next w g

private theorem Within.fold {step : σ → α → Run σ} {xs : List α}
    (ok : ∀ x ∈ xs, ∀ s, l.Within (step s x)) (init : σ) :
    l.Within (xs.foldlM step init) := by
  induction xs generalizing init with
  | nil => exact .ret _
  | cons x xs ih =>
    rw [List.foldlM_cons]
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp ok
    exact (head _).bind (ih tail)

private theorem Within.get {x : Option α} {u : α → Run β}
    (more : ∀ a, x = some a → l.Within (u a)) : l.Within (original x >>= u) := by
  cases x with
  | none => exact .lift none
  | some a => exact more a rfl

private theorem within_range {base : Nat} {d : Directory} (e : Effects σ)
    (plain : ReleaseControl.Invoke σ) (call : ExecutionReads.Invoke σ)
    {fuel pos : Nat} {depth : Depth} {code : Bytes} {ords : List Nat}
    {active : List (Option Nat)} (ok : l.fits base d fuel pos depth code active)
    (member : ords.head? ∈ active) (ifs : Nat) (s : σ) :
    l.Within (range base d none e plain call fuel pos depth code ords ifs s Extensions.reader) := by
  induction fuel generalizing pos depth code active ords ifs s with
  | zero => cases code <;> first | exact .ret _ | exact .lift _
  | succ fuel ih =>
    cases code with
    | nil => exact .ret _
    | cons h tail =>
      rw [range]
      apply Within.get
      intro f parsed
      rw [fits, parsed] at ok
      simp only [Bool.and_eq_true] at ok
      obtain ⟨header, rest⟩ := ok
      cases f with
      | special a r =>
        cases a <;> simp only [Bool.false_eq_true] at rest
        all_goals
          simp only [enter, fetch]
          refine Within.bind (Within.bind (Within.bind (.step header) (fun _ => .ret _))
            (fun _ => .lift _)) ?_
          intro action
          cases action <;> first | exact .lift _ | exact ih rest member _ _
      | ordinary frame =>
        cases frame <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at rest
        case op args r =>
          obtain ⟨checked, fits⟩ := rest
          simp only [enter, fetch]
          refine Within.bind (Within.bind (Within.bind (.step header) ?_) (fun _ => .lift _)) ?_
          · intro _
            split
            · rename_i x len eq
              exact .step (slice checked member eq)
            · exact .ret _
          intro action
          cases action <;> first | exact .lift _ | exact ih fits member _ _
        case loop last body r =>
          obtain ⟨inner, after⟩ := rest
          simp only [enter, fetch]
          refine Within.bind (Within.bind (Within.bind (.step header) (fun _ => .ret _))
            (fun _ => .lift _)) ?_
          intro action
          cases action <;> first | exact .lift _ | skip
          refine Within.bind (Within.fold ?_ _) (fun _ => ih after member _ _)
          intro i hi st
          exact ih (ords := i::ords) inner (List.mem_map.mpr ⟨i,hi,rfl⟩) _ _
        case branch cond n yes no r =>
          obtain ⟨⟨ty, tn⟩, after⟩ := rest
          simp only [enter, fetch]
          refine Within.bind (Within.bind (Within.bind (.step header) (fun _ => .ret _))
            (fun _ => .lift _)) ?_
          intro action
          cases action <;> first | exact .lift _ | skip
          rename_i truth _
          cases truth
          · exact Within.bind (ih tn member _ _) (fun _ => ih after member _ _)
          · exact Within.bind (ih ty member _ _) (fun _ => ih after member _ _)

/-- A static predicate on the original program bytes. Admission scans
read no execution pages, so they can still reject or signal SUCCESS. -/
def certified (l : Layout) (program : Bytes) : Bool :=
  match ReleaseLocations.parse program with
  | none => false
  | some (p, _) =>
    let d := ReleaseLocations.directory program p
    l.fits p.main.start d d.main.length 0 ⟨0,0⟩ d.main [none]

private theorem within_body {program : Bytes} (ok : l.certified program)
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (args : Bytes) (remaining : Nat) :
    l.Within (activeBody ctx host program args remaining) := by
  unfold certified at ok
  split at ok
  · contradiction
  rename_i p cost parsed
  rw [activeBody, parsed]
  apply Within.get
  rintro _ eq
  cases eq
  apply Within.bind (.lift _)
  intro _
  apply Within.bind (.lift _)
  intro admitted
  cases admitted with
  | success => exact .ret _
  | ready a =>
    dsimp only
    cases scan (ReleaseLocations.directory program p) none
        (ReleaseLocations.directory program p).main Extensions.reader with
    | invalid => exact .lift _
    | success => exact .ret _
    | code _ =>
      apply Within.bind (within_range _ _ _ (ords := []) ok (by simp) _ _)
      intro final
      exact Within.bind (.lift _) (fun _ => .ret _)

/-- Every execution of the certified bytes has a trace contained in
the indicated pages, including both instruction and PROGRAM reads. -/
theorem trace {program : Bytes} (ok : l.certified program)
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (args : Bytes) (remaining : Nat) :
    ∃ xs, ActiveTrace ctx host program args remaining xs ∧
      ∀ x ∈ xs, x < l.size ∧ x / 2048 ∈ l.pages := by
  obtain ⟨plain, fields, bound, eq⟩ := within_body ok ctx host args remaining
  have project : Projects (activeBody ctx host program args remaining) plain := ⟨fields, eq⟩
  have same := (project.erase 0).symm.trans (activeUnrestricted ctx host program args remaining 0)
  refine ⟨offsets fields, ?_, bound⟩
  intro tape frontier
  rw [eq, replay_eq, same]

/-- A positive result certifies a common schedule for these bytes
under every successful large P2 encoding. A negative result is inconclusive. -/
def check (program : Bytes) (pages : List Nat) : Bool :=
  pages.length ≤ 56 && (Layout.mk program.length pages).certified program

open Zstd in
/-- The only program-specific premise besides successful large-program
decoding is a static certificate over the active parser. -/
theorem shared {body : List WordEncoding.Byte} {physical : Nat} {result : Zstd.Result}
    {pages : List Nat}
    (ok : decodeWith wire (taggedItem body) physical = some result)
    (large : 131072 < result.output.size)
    (certificate : check result.output.toList pages) :
    ∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape body tape)) physical = some result ∧
      GoodSchedule.Preserves result.output.toList (some tape) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at certificate
  obtain ⟨small, certificate⟩ := certificate
  apply GoodSchedule.automatic_sparse ok large _ small
  intro ctx host args remaining _ _
  simpa using trace certificate ctx host args remaining

-- A two-iteration indexed slice reads bytes 0–3 then 4–7. Changing the
-- base by one makes only the second iteration leave the program.
example : check [0, 0x50, 1, 4, 0x30, 0xcf, 0, 4] [0] = true := by decide
example : check [0, 0x50, 1, 4, 0x30, 0xcf, 1, 4] [0] = false := by decide

-- TXGET INPUT_LEAFHASH consumes its index even when the operand
-- would end preflight as an instruction header.
example : check [0, 0xb0, 0x30, 6, 0x80] [0] = true := by decide
example : check [0, 0xb0, 0x30, 6] [0] = false := by decide

end Layout
end RegScript.ScheduleFootprint
