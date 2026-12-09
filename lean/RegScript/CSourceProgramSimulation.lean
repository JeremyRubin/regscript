import RegScript.CSourceExecuteOrdinary
import RegScript.CSourceExecutionProof
import RegScript.CSourceSigSiteLayout
import RegScript.CSourceMixedCursor
import RegScript.CSourceMixedReceipt
import RegScript.NativeExecuteWindows

namespace RegScript.CSource.ProgramSimulation
open VM Wire Native Native.Execute MixedExec ExecuteControl ExecutionProof Driver

/-- Static coverage inspects both arms and loop bodies irrespective of the
witness or budget. The constructors of Window follow decoded boundaries. -/
def Covered (wire : Bytes) : Prop :=
  ∀ pc hi, Window wire pc hi → ∀ h tail, rangeBytes wire pc hi = h :: tail →
    ∃ fr, frame h tail = some fr ∧ match fr with
      | .op args _ => Supported h args ∨ SigSite.LayoutForm h args
      | .branch .. | .loop .. => True
      | .success => False

private def result (c : Step.State μ) (out : Option (Step.State μ)) : Option (Status × Step.State μ) :=
  some <| match out with | some t => (.complete, t) | none => (.invalid, c)

def header (e : Env σ) (c : Step.State (MixedExec.State σ)) : Option (Status × Step.State (MixedExec.State σ)) := do
  match ScanHeader.decode e.program (window c) with
  | some (.op args _) =>
    let (h, _) ← Reader.byte? e.program (window c)
    if SigSite.isLayout h args then result c (SigSite.layoutHeader e c) else result c (ordinary e c)
  | some (.loop ..) | some (.branch ..) => result c (ExecuteControl.header e.fetch e c)
  | some .success => some (.marker,c)
  | none => some (.invalid,c)

def engine (e : Env σ) (install : Resident → MixedExec.State σ) : Engine (MixedExec.State σ) where
  install
  observe := MixedReceipt.native e
  header := fun _ _ _ => header e

private def Rel (e : Env σ) (budget : UInt32) (c : Step.State (MixedExec.State σ))
    (t : Native.Execute.State × Machine) := Windows e.program t.1 ∧ Related e 4000000 budget.toNat c t

private theorem each (e : Env σ) (install : Resident → MixedExec.State σ) (budget : UInt32)
    (size : e.program.length ≤ 4000000) (supported : Covered e.program)
    (faithful : ∀ site flag, (e.host site flag).map Subtype.val = e.ctx.sighash site.toNat flag)
    (c : Step.State (MixedExec.State σ)) (t : Native.Execute.State × Machine)
    (related : Rel e budget c t) :
    Option.Rel (Sum.LiftRel (finalAgrees (engine e install) e.ctx budget) (Rel e budget))
      (transition (engine e install) e.ctx e.program c) (executionStep e.ctx e.program t) := by
  obtain ⟨s,m⟩ := t
  obtain ⟨wins, rep, good, rfl⟩ := related
  change Windows e.program s at wins
  change Rep c s at rep
  by_cases end_ : c.pos = c.limit
  · obtain done | ⟨next, logical, actual, spec, control, payload⟩ :=
      step_end e.ctx e.program (view e c.payload) ((engine e install).header e.ctx e.program) rep end_
    · rw [transition, done.1, done.2]
      exact .some (.inl ⟨MixedReceipt.native_valid e c.payload budget good, MixedReceipt.native_view ..⟩)
    · rw [transition, actual, spec]
      refine .some (.inr ⟨wins.next spec, control, ?_, ?_⟩)
      · rwa [payload]
      · rw [payload]
  · have pc := rep.fields.1
    have lim := rep.fields.2.1
    obtain ⟨ordered, bound⟩ := wins.current.bounds
    have live : (window c).Live e.program 4000000 := by
      rw [pc,lim] at ordered
      rw [lim] at bound
      exact ⟨ordered, Nat.le_trans bound size, by simpa [window] using bound, by simp [window]⟩
    have win : (window c).unread e.program = rangeBytes e.program s.pc s.limit := by
      simp [window, Reader.unread, rangeBytes, pc, lim]
    cases bytes : rangeBytes e.program s.pc s.limit with
    | nil =>
      have n := Reader.unread_length live
      rw [win, bytes] at n
      change 0 = c.limit.toNat - c.pos.toNat at n
      have neq : c.pos.toNat ≠ c.limit.toNat := fun eq => end_ (UInt64.toNat_inj.mp eq)
      omega
    | cons h tail =>
      obtain ⟨fr, parsed, ok⟩ := supported _ _ wins.current _ _ bytes
      have decoded := ScanHeader.decode_eq live (by decide)
      rw [win, bytes] at decoded
      change ScanHeader.decode e.program (window c) = frame h tail at decoded
      rw [parsed] at decoded
      have dispatch {out : Option (Step.State (MixedExec.State σ))} (source : header e c = result c out)
          (law : Option.Rel (fun c v => ∃ next, v = Sum.inr next ∧ Related e 4000000 budget.toNat c next)
            out (executionStep e.ctx e.program (s,view e c.payload))) :
          Option.Rel (Sum.LiftRel (finalAgrees (engine e install) e.ctx budget) (Rel e budget))
            (transition (engine e install) e.ctx e.program c)
            (executionStep e.ctx e.program (s,view e c.payload)) := by
        unfold transition
        rw [Step.call_header _ _ _ end_]
        dsimp only [Step.withSourceRepeat, engine]
        rw [source]
        generalize spec : executionStep e.ctx e.program (s,view e c.payload) = x at law ⊢
        cases law with
        | none => exact .none
        | some pair =>
          obtain ⟨⟨next,vm⟩, rfl, rel⟩ := pair
          exact .some (.inr ⟨wins.next spec, rel⟩)
      cases fr with
      | success => contradiction
      | op args rest =>
        have parts := frame_partitions h tail _ parsed
        change tail = args ++ rest at parts
        subst tail
        have read := (BaseValue.advance live (win.trans bytes)).1
        by_cases layout : SigSite.isLayout h args = true
        · apply dispatch (out := SigSite.layoutHeader e c) (by simp [header, decoded, read, layout])
          exact SigSite.layoutHeader_eq e rep wins good budget.toNat_lt live size
            ((SigSite.isLayout_iff ..).mp layout) bytes
        have covered := ok.resolve_right (fun form => layout ((SigSite.isLayout_iff ..).mpr form))
        let op : Instruction := ⟨h,args,covered⟩
        have inp : (window c).unread e.program = op.header :: (op.args ++ rest) := win.trans bytes
        apply dispatch (out := ordinary e c) (by simp [header, decoded, read, layout])
        exact ordinary_eq_of_len e rep good budget.toNat_lt live (by decide) op rest bytes faithful
          (fun _ run => header_len e (sync c) op _ rest live inp run)
      | loop n body rest =>
        apply dispatch (out := ExecuteControl.header e.fetch e c) (by simp [header, decoded])
        exact ExecuteControl.header_eq e.fetch e e.sized rep good budget.toNat_lt live (by decide) bytes parsed rfl
      | branch sel width yes no rest =>
        apply dispatch (out := ExecuteControl.header e.fetch e c) (by simp [header, decoded])
        exact ExecuteControl.header_eq e.fetch e e.sized rep good budget.toNat_lt live (by decide) bytes parsed rfl

/-- A single simulation covers all frames and ordinary instructions in the
program. Its only program premise describes decoded syntax. -/
def simulation (e : Env σ) (install : Resident → MixedExec.State σ) (slots : Scratch)
    (m : Resident) (budget : UInt32) (initial : Valid e (install m) 4000000 budget.toNat)
    (start : view e (install m) = m.view) (size : e.program.length ≤ 4000000) (sup : Covered e.program)
    (faithful : ∀ site flag, (e.host site flag).map Subtype.val = e.ctx.sighash site.toNat flag) :
    Simulation (engine e install) slots e.ctx e.program m budget where
  relates := Rel e budget
  each := each e install budget size sup faithful
  initial := by
    have fits : e.program.length.toUInt64.toNat = e.program.length :=
      UInt64.toNat_ofNat_of_lt' (by change e.program.length < 2^64; omega)
    refine ⟨Windows.start _, ?_, initial, start⟩
    have h := Rep.start (ScanPass.start e.program slots (install m)) rfl rfl rfl rfl
    change Rep _ ⟨0,e.program.length.toUInt64.toNat,[],[]⟩ at h
    rwa [fits] at h

end RegScript.CSource.ProgramSimulation
