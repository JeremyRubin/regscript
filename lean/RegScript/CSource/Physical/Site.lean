import RegScript.CSource.Physical.Body
import RegScript.CSource.Physical.Interpreter
import RegScript.CSource.Site.Layout.Callback
import RegScript.ReleaseSiteRoutine

namespace RegScript.CSource.PhysicalSite
open ReleaseControl ReleaseSite

private def bytes (os : List Nat) := ∀ x ∈ os, x < 256

private theorem mainSites (d : Directory) (scratch : Driver.Scratch) (root : List Instr)
    (scanned : scan d false d.main = .code root) (small : d.main.length ≤ 4000000)
    (xs : List Instr) (os : List Nat) (ok : bytes os)
    (covers : ∀ off rel, Focus off rel xs → Focus off (os.reverse++rel) root) :
    Sites (Agrees (ReleaseLayout.callback d scratch) (siteAt d)) os xs := by
  cases xs with
  | nil => exact .nil os
  | cons i xs =>
    have tail := mainSites d scratch root scanned small xs os ok
      (fun off rel f => covers off rel (.tail i f))
    cases i with
    | atom off a =>
      apply Sites.atom _ tail
      cases a with
      | ordinary h args =>
        intro _
        have here := covers off [] (.here (.ordinary h args) xs)
        exact ReleaseLayout.callback_eq d scratch root scanned small os off (by simpa using here) ok
      | _ => trivial
    | branch cond yes no =>
      exact .branch cond
        (mainSites d scratch root scanned small yes os ok (fun off rel f => covers off rel (.left _ _ _ f)))
        (mainSites d scratch root scanned small no os ok (fun off rel f => covers off rel (.right _ _ _ f))) tail
    | loop n size body =>
      refine .loop size (fun o bound => ?_) tail
      apply mainSites d scratch root scanned small body (o::os)
      · intro x member
        rcases List.mem_cons.mp member with eq | old
        · subst x; have := n.toNat_lt; omega
        · exact ok x old
      · intro off rel found
        simpa [List.reverse_cons,List.append_assoc] using covers off (o::rel) (.loop _ _ _ _ found)
termination_by sizeOf xs

private theorem typed (d : Directory) (definition : Bool) (e : Effects σ) (call : Invoke σ)
    (wire : Bytes) (xs : List Instr) (scanned : scan d definition wire = .code xs)
    (os : List Nat) (ifs : Nat) (s : σ) :
    ReleaseReplay.range d definition e call wire.length 0 ⟨0,0⟩ wire os ifs s =
      execList e call os ifs s xs :=
  (ReleaseReplay.range_eq d definition e call _ _ _ _ [] xs scanned os ifs s).symm

private theorem callees (host : ReleaseMachine.Host) (other : List Nat → Nat → Option Nat)
    (d : Directory) (defs : List ReleaseReplay.Definition) :
    ReleaseReplay.invoke (ReleaseReplay.sourceEffects {host with siteAt := other}) d defs =
      ReleaseReplay.invoke (ReleaseReplay.sourceEffects host) d defs := by
  funext os ifs id s
  unfold ReleaseReplay.invoke
  cases rd : defs[id]? with
  | none => simp only [bind, Option.bind_none]
  | some defn =>
    by_cases room : defn.summary.peak.loops+os.length ≤ RoutineDepth.repeatLimit ∧
        defn.summary.peak.branches+ifs ≤ RoutineDepth.conditionalLimit
    · simp only [bind,Option.bind_some,guard,room,pure]
      have good := (DeclaredWalk.checked_def d defn).1
      rw [typed _ _ _ _ _ _ good,typed _ _ _ _ _ _ good]
      exact (definitionSites d _ _ _ _ [] defn.summary.code good other host.siteAt os (.nil _)).exec _ ifs s
    · simp [guard,room,failure,bind]

/-- Every ordinary opcode uses native machine services. For SIGSITE the
host borrows the active ordinals and runs the physical C layout walker. -/
noncomputable def engine (layoutScratch : Driver.Scratch) : PhysicalBody.Engine := fun d lexical =>
  Physical.effects {lexical with siteAt := ReleaseLayout.callback d layoutScratch}

theorem main_agrees (layoutScratch : Driver.Scratch) : PhysicalBody.MainAgrees (engine layoutScratch) := by
  intro ctx d h defs bounded scratch s size code parsed
  let host := {h with mainSize := d.main.length,siteAt := siteAt d}
  let other := ReleaseLayout.callback d layoutScratch
  let concrete := {host with siteAt := other}
  let p := @Physical.effects ctx concrete
  let src := ReleaseReplay.sourceEffects concrete
  let ref := ReleaseReplay.sourceEffects host
  change (DeclaredWalk.main scratch p (DeclaredWalk.call scratch p d (defs.map DeclaredBody.Def.ofChecked)) d s).map
    Physical.view = ReleaseReplay.range d false ref (ReleaseReplay.invoke ref d defs) _ _ _ _ _ _ _
  rw [DeclaredWalk.program_project (Physical.projects concrete) d defs bounded scratch s size code parsed]
  change ReleaseReplay.range d false src (ReleaseReplay.invoke src d defs) _ _ _ _ _ _ _ = _
  have same := callees host other d defs
  change ReleaseReplay.invoke src d defs = ReleaseReplay.invoke ref d defs at same
  rw [same,typed _ _ _ _ _ _ parsed,typed _ _ _ _ _ _ parsed]
  have cert := mainSites d layoutScratch code parsed size code [] (by intro i mem; cases mem)
    (by intro off rel found; simpa using found)
  exact cert.exec (host := host) _ 0 _

end RegScript.CSource.PhysicalSite
