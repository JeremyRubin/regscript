import RegScript.Nano.Mounted.Release
import RegScript.Nano.Mounted.Seed
import RegScript.Nano.Mounted.Main
import RegScript.Nano.Mounted.Routine

set_option maxRecDepth 8192

namespace RegScript.NanoBase.MountedExecution
open MountedScan MountedSeed PresentedExecution DirectorySpans TapeWalk TapeRefinement TapeInvocation ReleaseControl OperandFrame

private abbrev cs := RawSpend.cells
private abbrev M (s : PresentedFrame.Shape) (extra : Nat) := PresentedWalk.size s 64 cs (workspace extra)

private theorem stages {a b : Nat} (sc : Layout a b) (prepare intervals : Body a) (fresh seed walk : Body b)
    (f : Frame b) :
    run ((sc.link (prepare.seq intervals)).seq (fresh.seq (seed.seq walk))) f =
      ((run prepare (sc.get f)).bind (run intervals)).bind (fun t => (run (fresh.seq seed) (sc.put f t)).bind (run walk)) := by
  simp only [run,Layout.link_eq]
  cases run prepare (sc.get f) with
  | none => rfl
  | some a =>
    simp only [Option.bind_some]
    cases run intervals a with
    | none => rfl
    | some t => simpa only [Option.map_some,Option.bind_some] using (Option.bind_assoc (run fresh (sc.put f t)) (run seed) (run walk)).symm

/-- Physical verification up to the first executable instruction. -/
def enter (s : PresentedFrame.Shape) (extra : Nat) (f : Frame (M s extra)) := do
  let sc := scan s extra
  let t ← run (PresentedScan.body s) (sc.get f)
  run ((fresh s cs extra).seq (PresentedWalk.seed s 64 cs (workspace extra))) (sc.put f t)

private theorem source (s : PresentedFrame.Shape) (extra : Nat) (f : Frame (M s extra)) :
    enter s extra f =
      ((run (PresentedScan.prepare s) ((scan s extra).get f)).bind
        (run (PresentedScan.intervals s (List.finRange (min (PresentedScan.cap s) 255))))).bind
          (fun t => run ((fresh s cs extra).seq (PresentedWalk.seed s 64 cs (workspace extra))) ((scan s extra).put f t)) := rfl

theorem enter_eq (s : PresentedFrame.Shape) (extra : Nat) (arms : Handlers (M s extra)) (f : Frame (M s extra)) :
    run (PresentedExecution.execute s cs extra arms) f = (enter s extra f).bind
      (run (PresentedWalk.execute s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra arms))) := by
  rw [PresentedExecution.execute,PresentedWalk.body,PresentedScan.body,stages]
  rw [source]
  exact (Option.bind_assoc _ _ _).symm

theorem rejected (s : PresentedFrame.Shape) (extra : Nat) (arms : Handlers (M s extra)) (f : Frame (M s extra))
    (h : run (PresentedScan.prepare s) ((scan s extra).get f)=none) :
    run (PresentedExecution.execute s cs extra arms) f=none := by
  rw [PresentedExecution.execute,PresentedWalk.body,PresentedScan.body,stages,h]
  rfl

private theorem rejectedOfRel {p : α → β → Prop} {x : Option α} (h : Option.Rel p x none) : x=none := by cases h; rfl

private theorem seeded {P : α → Bool → Prop} {Q : β → γ → Prop} {scanned : Option α}
    (accepted : Option Bool) (h : Option.Rel P scanned accepted)
    (start : α → Option β) (out : Option γ)
    (bad : accepted=none → out=none)
    (next : ∀ f early, scanned=some f → accepted=some early → P f early → Option.Rel Q (start f) out) :
    Option.Rel Q (scanned.bind start) out := by
  cases accepted with
  | none => cases h;rw [bad rfl];exact .none
  | some b => cases h with | some match_ => exact next _ _ rfl rfl match_

private theorem setup {p : α → β → Prop} {q : γ → β → Prop} {x : Option α} {y : Option β}
    (h : Option.Rel p x y) (step : α → Option γ)
    (ok : ∀ a b, p a b → ∃ g, step a=some g ∧ q g b) : Option.Rel q (x.bind step) y := by
  cases h with
  | none => exact .none
  | some pair =>
    obtain ⟨g,done_,h⟩ := ok _ _ pair
    rw [Option.bind_some,done_];exact .some h

/-- Full directory and main scan, bank installation, meter and stream cursor
before execution. This stage has no opcode, host or effect hypotheses. -/
theorem start (s : PresentedFrame.Shape) (extra : Nat) (f : Frame (M s extra))
    (a : Frame (PresentedAdmission.size s)) (live stream : Bytes) (plan : DirectorySpans.Plan) (cost : Nat)
    (paid : PooledEntry.Receipt) (entry : Frame (PresentedScan.size s))
    (prepared : run (PresentedScan.prepare s) ((scan s extra).get f)=some entry)
    (retained : (PresentedScan.retained s).get entry=a)
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s a) (plan,cost))
    (paidOk : EntryProgram.unpack (CandidateProbe.bits ((PresentedAdmission.receipt s).get a))=some paid)
    (empty : ∀ id j, let cell := ((StoreFrame.store 64 cs).bank id).slots j
      (store s extra).get f (cell.pin OperandFrame.live)=false) :
    let d := plan.materialize (live.map UInt8.toFin)
    Option.Rel (fun g early => MountedDirectory.Result s a d ((scan s extra).get g) early ∧ Initially s extra plan stream paid g)
      (enter s extra f) (ScanDefinitions.decision d) := by
  let sc := scan s extra
  let d := plan.materialize (live.map UInt8.toFin)
  have scanned := MountedDirectory.checked s a live plan cost report parsed entry retained
  rw [source,prepared,Option.bind_some]
  apply setup scanned
  intro t early ready
  let mounted := sc.put f t
  have load : sc.get mounted=t := Layout.get_put ..
  have result : MountedDirectory.Result s a d (sc.get mounted) early := load ▸ ready
  have same : (store s extra).get mounted=(store s extra).get f := by
    have away := OperandFrame.before_symm _ _ (PresentedWalk.scanned_store s 64 cs (workspace extra))
    change before (store s extra) sc at away
    funext i
    change sc.put f t ((store s extra).pin i)=_
    simp only [Layout.put,away i,Layout.get]
  have blank : ∀ id j, let cell := ((StoreFrame.store 64 cs).bank id).slots j
      (store s extra).get mounted (cell.pin OperandFrame.live)=false := by
    intro id j
    exact (congrFun same _).trans (empty id j)
  obtain ⟨g,ran,proved,liveState⟩ := MountedSeed.start s extra mounted a live plan cost stream paid early
    result parsed report paidOk blank
  exact ⟨g,ran,proved,liveState⟩

/-- The admitted directory decides which routine and main bytes the raw
walker sees. The remaining hypotheses are the per-instruction contracts
on the common frame and its stream-exhaustion and initial-state relation. -/
theorem funded (s : PresentedFrame.Shape) (extra : Nat) (arms : Handlers (M s extra)) (f : Frame (M s extra))
    (a : Frame (PresentedAdmission.size s)) (live stream : Bytes) (plan : DirectorySpans.Plan) (cost : Nat)
    (paid : PooledEntry.Receipt) (entry : Frame (PresentedScan.size s)) (host : ReleaseMachine.Host) (available : Nat)
    (rel : Relation (M s extra) ReleaseMachine.State)
    (prepared : run (PresentedScan.prepare s) ((scan s extra).get f)=some entry)
    (retained : (PresentedScan.retained s).get entry=a)
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (plan,cost))
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) plan.header (registers s a) (plan,cost))
    (paidOk : EntryProgram.unpack (CandidateProbe.bits ((PresentedAdmission.receipt s).get a))=some paid)
    (budget : cost≤available) (balance : paid.remaining.toNat=available-cost)
    (empty : ∀ id j, let cell := ((StoreFrame.store 64 cs).bank id).slots j
      (store s extra).get f (cell.pin OperandFrame.live)=false)
    (initialRep : let d := plan.materialize (live.map UInt8.toFin)
      ∀ g early, enter s extra f=some g → ScanDefinitions.decision d=some early →
      MountedDirectory.Result s a (plan.materialize (live.map UInt8.toFin)) ((scan s extra).get g) early →
      Initially s extra plan stream paid g → rel [] [] g (initial plan stream paid))
    (checks : ∀ g st, rel [] [] g st →
      (readWord g (PresentedWalk.pins s 64 cs (workspace extra)).streamPosition.pin=s.stream ↔ st.stream.isEmpty=true))
    (effects : let d := plan.materialize (live.map UInt8.toFin)
      let e := MountedRelease.effects {host with program := live} d
      let pins := PresentedWalk.pins s 64 cs (workspace extra)
      let ops := PresentedWalk.arms s 64 cs (workspace extra) (by decide) (PresentedExecution.handlers s cs extra arms)
      ∀ defs, (d.starts.2.zip d.routines).mapM (ReleaseControl.routine d)=some defs →
        ScanDefinitions.decision d=some false →
        EffectsAt pins ops false false (ProgramTokens.source d none (registers s a).bytes.toList) plan.main.start
          (TapeWalk.invoke pins ops defs.length) (relative plan.main.start e) (ReleaseControl.invoke e defs) rel (AtomPath.Located d false plan.main.start)) :
    Option.Rel (rel [] []) (run (PresentedExecution.execute s cs extra arms) f)
      (ReleaseInterpreter.run host live stream available) := by
  let d := plan.materialize (live.map UInt8.toFin)
  let e := MountedRelease.effects {host with program := live} d
  rw [←MountedRelease.release host live stream plan cost available parsed budget,←balance]
  change Option.Rel _ _ (MountedRelease.afterDirectory e d (initial plan stream paid))
  unfold MountedRelease.afterDirectory
  let sc := scan s extra
  let ops := PresentedExecution.handlers s cs extra arms
  have scanned := start s extra f a live stream plan cost paid entry prepared retained parsed report paidOk empty
  rw [enter_eq]
  dsimp only at effects ⊢
  change Option.Rel _ _ (ScanDefinitions.decision d) at scanned
  unfold ScanDefinitions.decision at scanned
  cases status : definitionsUsing frame d with
  | none =>
    rw [status] at scanned
    rw [rejectedOfRel scanned];exact .none
  | some result =>
    rw [status,Option.bind_some] at scanned
    simp only [bind,Option.bind_some]
    cases result with
    | success =>
      apply seeded _ scanned
      · intro no; contradiction
      · intro g early reached accepted ready
        have hit : early=true := (Option.some.inj accepted).symm
        subst early
        have decision : ScanDefinitions.decision d=some true := by
          rw [ScanDefinitions.decision,status];rfl
        have flag : g ((PresentedWalk.pins s 64 cs (workspace extra)).main.pin
            (ProgramFrame.stopPin (PresentedScan.cap s)))=true := ready.1.stop
        rw [PresentedWalk.execute,TapeMain.marker _ _ _ _ _ flag]
        exact .some (initialRep g true reached decision ready.1 ready.2)
    | ready defs =>
      have found := (ready_iff frame d (d.starts.2.zip d.routines) defs).mp status
      have decision : ScanDefinitions.decision d=ProgramFrame.accepted (ReleaseControl.scan d none d.main) := by
        rw [ScanDefinitions.decision,status];rfl
      apply seeded _ scanned
      · intro no
        change ProgramFrame.accepted (ReleaseControl.scan d none d.main)=none at no
        cases m : ReleaseControl.scan d none d.main <;> simp [m,ProgramFrame.accepted] at no ⊢
      · intro g early reached accepted ready
        obtain ⟨proved,liveState⟩ := ready
        have hit := decision.trans accepted
        exact MountedMain.execute s 64 cs (workspace extra) (by decide) ops g a live plan cost defs e
          (fun st => st.stream.isEmpty) rel _ (initialRep g early reached hit proved liveState) report parsed early proved accepted checks found
          (fun ordinary => effects defs found (ordinary ▸ hit))

end RegScript.NanoBase.MountedExecution
