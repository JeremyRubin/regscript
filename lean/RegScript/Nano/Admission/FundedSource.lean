import RegScript.Nano.Original.Debit
import RegScript.Nano.Mounted.Receipt
import RegScript.ReleaseRemaining
import RegScript.BaseMode

namespace RegScript.NanoBase.PresentedScan
open PooledEntry

private def entry (stream item control : Bytes) (annex : Option Bytes) (env : ReleaseHost.Envelope) : Input :=
  ⟨stream,env.program,item.length,control,annex⟩

/-- Authentication determines the source host once the original input and
the selected envelope are known. -/
def hostFor (tx : Host.Tx) (idx : UInt32) (i : Host.Input) (env : ReleaseHost.Envelope) : ReleaseMachine.Host :=
  let ctx := ReleaseHost.contextUsing Hash.sha256 tx idx i env
  { context := ctx, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg),
    mainSize := 0, siteAt := fun _ _ => none }

def publicResult (paid : Receipt) (st : ReleaseMachine.State) : Observation :=
  let r := ReleaseInterpreter.bodyReceipt paid st
  ⟨true,r.remaining,r⟩

def sourceRun (tx : Host.Tx) (idx : UInt32) (i : Host.Input) (stream : Bytes) (ticks : UInt32) (v : Funded) := do
  let pre ← atEntry v.layout.1.program.length ticks
  let st ← ReleaseInterpreter.run (hostFor tx idx i v.layout.1) v.layout.1.program stream pre.remaining.toNat
  return publicResult v.paid st

private theorem bodyDirectory (p : Bytes) :
    ReleaseDirectory.parse p=(DirectoryPosition.parse (p.map UInt8.toFin)).map
      (fun (d,cost) => (d.materialize (p.map UInt8.toFin),cost)) := by
  rw [DirectoryPosition.parse_eq];exact (DirectorySpans.parse_eq _).symm

private theorem noDirectory (host : ReleaseMachine.Host) (p stream : Bytes) (n : Nat)
    (h : DirectoryPosition.parse (p.map UInt8.toFin)=none) : ReleaseInterpreter.run host p stream n=none := by
  change (ReleaseDirectory.parse p).bind _=_
  rw [bodyDirectory,h];rfl

private theorem unpaid (host : ReleaseMachine.Host) (p stream : Bytes) (n cost : Nat) (plan : DirectorySpans.Plan)
    (parsed : DirectoryPosition.parse (p.map UInt8.toFin)=some (plan,cost)) (h : ¬cost≤n) :
    ReleaseInterpreter.run host p stream n=none := by
  change (ReleaseDirectory.parse p).bind _=_
  rw [bodyDirectory,parsed]
  simp only [Option.map_some,Option.bind_some,guard,h,if_false,bind,failure,Option.bind_none]

private theorem atSource (e : Input) (t : UInt32) (host : ReleaseMachine.Host) :
    PooledEntry.pooled e t (ReleaseInterpreter.bodyServices ReleaseInterpreter.run host (fun _ _ _ => true) true)=
      ((do guard (e.admissible t)
           let pre ← atEntry e.decoded.length t
           let st ← ReleaseInterpreter.run host e.decoded e.stream pre.remaining.toNat
           return publicResult pre st)).getD CSource.ReleasePublic.zero := by
  unfold PooledEntry.pooled verifyInput ReleaseInterpreter.bodyServices
  cases allowed : e.admissible t <;> simp only [guard,Bool.false_eq_true,if_false,if_true,bind,pure,
    Option.bind_none,Option.bind_some,failure] <;> try rfl
  cases first : atEntry e.decoded.length t <;> simp only [Option.bind_none,Option.bind_some] <;> try rfl
  rename_i pre
  cases ran : ReleaseInterpreter.run host e.decoded e.stream pre.remaining.toNat <;> rfl

/-- Base verification factored at the same funded directory returned by
the physical scanner. Rejection before that boundary returns zero. -/
theorem baseFromFunding (tx : Host.Tx) (idx : UInt32) (i : Host.Input) (selected : tx.inputs[idx.toNat]?=some i)
    (stream item control : Bytes) (annex : Option Bytes) (t : UInt32) :
    BaseMode.verify tx idx ([stream,item,control]++annex.toList) t =
      ((fundedInput i.spent.script stream item control annex t).bind
        (sourceRun tx idx i stream t)).getD CSource.ReleasePublic.zero := by
  let auth := CompiledEnvelope.frame FourHWire.decode i.spent.script stream item control annex
  have received : ReleaseHost.authenticate i.spent ([stream,item,control]++annex.toList)=auth := by
    change ReleaseHost.authenticateUsing Hash.sha256 FourHWire.decode i.spent _=auth
    rw [←CompiledEnvelope.authenticate_eq];cases annex <;> rfl
  unfold BaseMode.verify BaseMode.verifyUsing BaseMode.verifyComparing ReleaseHost.presentedUsing
  change ((tx.inputs[idx.toNat]?).bind _).getD _=_
  rw [selected,Option.bind_some]
  change ((ReleaseHost.authenticate i.spent ([stream,item,control]++annex.toList)).bind _).getD _=_
  rw [received]
  unfold fundedInput PresentedAdmission.source
  dsimp only [auth]
  cases ha : CompiledEnvelope.frame FourHWire.decode i.spent.script stream item control annex with
  | none => rfl
  | some env =>
    let e := entry stream item control annex env
    have shown : CSource.ReleasePublic.pooled ReleaseInterpreter.run (hostFor tx idx i env)
          (fun _ _ _ => true) true ([stream,env.program,control]++annex.toList) item.length (some t)=
          PooledEntry.pooled e t (ReleaseInterpreter.bodyServices ReleaseInterpreter.run (hostFor tx idx i env) (fun _ _ _ => true) true) := by
      cases annex <;> rfl
    change CSource.ReleasePublic.pooled ReleaseInterpreter.run (hostFor tx idx i env) (fun _ _ _ => true) true ([stream,env.program,control]++annex.toList) item.length (some t)=_
    rw [shown,atSource]
    let host := hostFor tx idx i env
    change ((do guard (e.admissible t)
                let pre ← atEntry env.program.length t
                let st ← ReleaseInterpreter.run host env.program stream pre.remaining.toNat
                return publicResult pre st)).getD _=_
    simp only [bind,Option.bind_some]
    cases dir : DirectoryPosition.parse (env.program.map UInt8.toFin) with
    | none =>
      have rejected := noDirectory host env.program stream
      cases allowed : e.admissible t <;>
        simp only [guard,Bool.false_eq_true,if_false,if_true,pure,failure,Option.bind_none,Option.bind_some,Option.getD_none] <;> try rfl
      cases first : atEntry env.program.length t with
      | none => rfl
      | some pre => rw [Option.bind_some,rejected _ dir];rfl
    | some pair =>
      obtain ⟨plan,cost⟩ := pair
      let v : PresentedAdmission.LayoutResult := (env,plan,cost)
      have paid := PresentedAdmission.originalDebit i.spent.script stream item control env.program annex t cost
      change _=(if e.admissible t then (atEntry env.program.length t).bind (EntryProgram.directoryReceipt · cost) else none) at paid
      change _=(((EntryProgram.unpack (PresentedAdmission.debit (PresentedFrame.shape i.spent.script stream item control annex)
        control annex env.program.length t cost)).map (Funded.mk v)).bind (sourceRun tx idx i stream t)).getD _
      rw [paid]
      cases allowed : e.admissible t <;> simp only [guard,Bool.false_eq_true,if_false,if_true,
        pure,failure,Option.bind_none,Option.bind_some,Option.map_none] <;> try rfl
      cases first : atEntry env.program.length t with
      | none => rfl
      | some pre =>
        simp only [Option.bind_some]
        cases budget : EntryProgram.directoryReceipt pre cost with
        | none =>
          have low : ¬cost≤pre.remaining.toNat := by
            intro enough;simp [EntryProgram.directoryReceipt,enough] at budget
          rw [unpaid host env.program stream pre.remaining.toNat cost plan dir low];rfl
        | some paid =>
          simp only [Option.map_some,Option.bind_some,sourceRun,bind]
          change ((ReleaseInterpreter.run host env.program stream pre.remaining.toNat).bind (fun st => some (publicResult pre st))).getD _ =
            ((atEntry env.program.length t).bind (fun pre => (ReleaseInterpreter.run host env.program stream pre.remaining.toNat).bind
              (fun st => some (publicResult paid st)))).getD _
          rw [first,Option.bind_some]
          cases ran : ReleaseInterpreter.run host env.program stream pre.remaining.toNat with
          | none => rfl
          | some st =>
            have chosen : ReleaseDirectory.parse env.program=some (plan.materialize (env.program.map UInt8.toFin),cost) := by
              rw [bodyDirectory,dir];rfl
            have upper := ReleaseMachine.remaining_after_directory host env.program stream pre.remaining.toNat cost _ chosen st ran
            have limit : st.remaining≤paid.remaining.toNat := by
              unfold EntryProgram.directoryReceipt at budget
              split at budget <;> cases budget
              exact (UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le pre.remaining.toNat cost) pre.remaining.toNat_lt)).symm ▸ upper
            change publicResult pre st=publicResult paid st
            unfold publicResult
            rw [MountedTrace.directoryReceipt pre paid cost st budget limit]

end RegScript.NanoBase.PresentedScan
