import RegScript.Nano.Site.Tape
import RegScript.Nano.Mounted.Main

namespace RegScript.NanoBase.WalkSite
open ReleaseControl DirectorySpans TapeWalk TapeRefinement CursorState OperandFrame MountedScan

/-- The authenticated directory determines the same main start and byte
extent on the physical wire and in the decoded release directory. -/
structure MainWindow (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s))
    (d : Directory) (base : Nat) : Prop where
  start : DirectoryMachine.val (registers s a) DirectoryMachine.position=base
  size : DirectoryMachine.val (registers s a) DirectoryMachine.mainSize=d.main.length
  bytes : ProgramTokens.At (registers s a).bytes.toList base d.main

theorem mainWindow (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s)) (live : Bytes)
    (p : DirectorySpans.Plan) (cost : Nat)
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) p.header (registers s a) (p,cost))
    (parsed : DirectoryPosition.parse (live.map UInt8.toFin)=some (p,cost)) :
    MainWindow s a (p.materialize (live.map UInt8.toFin)) p.main.start := by
  let backing := (registers s a).bytes.toList
  let d := p.materialize (live.map UInt8.toFin)
  have pref : backing.take live.length=live := by
    have eq := congrArg (List.map UInt8.ofFin) report.input.data
    have size := report.input.size
    simp only [List.length_map] at size
    simpa [DirectoryMachine.wire,List.map_map,Function.comp_def,backing,size] using eq
  have fit := (ScanBounds.directory _ _ _ parsed).spans p.main List.mem_cons_self
  simp only [List.length_map] at fit
  have backingRoom : p.main.start+p.main.size≤backing.length := by
    have h := congrArg List.length pref;simp only [List.length_take] at h;omega
  have actual : d.main=(live.drop p.main.start).take p.main.size := ScanDefinitions.spanBytes ..
  have size : d.main.length=p.main.size := by rw [actual,List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have view : (backing.drop p.main.start).take p.main.size=d.main :=
    (LiveWindow.slice backing live p.main.start p.main.size pref fit).trans actual.symm
  refine ⟨report.start.symm,report.extent.symm.trans size.symm,?_,?_,?_,?_⟩
  · exact backing.take p.main.start
  · exact (backing.drop p.main.start).drop p.main.size
  · simp only [List.length_take,Nat.min_eq_left (show p.main.start≤backing.length by omega)]
  · change backing=_;rw [←view,List.append_assoc,List.take_append_drop,List.take_append_drop]

set_option maxRecDepth 8192 in
/-- The opcode locator reads the raw receipt's directory words, source
byte window and live ordered ordinals, including after its own debit. -/
theorem mountedLocate (s : PresentedFrame.Shape) (bs cs ext : Nat) (work : Layout WalkTransaction.width ext)
    (f g : Frame (PresentedWalk.size s bs cs ext)) (a : Frame (PresentedAdmission.size s)) (d : Directory)
    (base pc : Nat) (refs : Ordinals _) (os : List Nat) (code : List Instr)
    (parsed : ReleaseControl.scan d false d.main=.code code)
    (hit : ReleaseSite.Focus (pc-base) os.reverse code) (origin : base≤pc)
    (window : MainWindow s a d base) (records : MountedDirectory.Result s a d ((PresentedWalk.scanned s bs cs ext).get f) false)
    (binds : Bindings (PresentedWalk.pins s bs cs ext) refs os f) (order : Ordered (PresentedWalk.pins s bs cs ext) refs)
    (charged : MeterViews.Stable s bs cs ext f g) :
    let p := PresentedWalk.pins s bs cs ext
    let w := (PresentedWalk.extension s bs cs ext).inside work
    let output := WalkTransaction.nextSite w
    let word := fun row => (PresentedWalk.word s bs cs ext row).pin
    ControlBranch.eval (plan p (word DirectoryMachine.position) (word DirectoryMachine.mainSize) pc output) g=
      (ReleaseSite.siteAt d os (pc-base)).bind fun v => if v<2^32 then some (output.put g (siteBits v)) else none := by
  let p := PresentedWalk.pins s bs cs ext
  have retained : MountedDirectory.Result s a d ((PresentedWalk.scanned s bs cs ext).get g) false :=
    MeterViews.scanned charged ▸ records
  have num (r : DirectoryMachine.Row) : number g (PresentedWalk.word s bs cs ext r).pin=DirectoryMachine.val (registers s a) r :=
    (MountedMain.onFrame s bs cs ext g r).trans (congrArg (fun v => DirectoryMachine.val (registers s v) r) retained.2)
  have slots := ordinalSlots binds order
  rw [←stableOrdinals charged] at slots
  have step := plan_release d (registers s a).bytes.toList base (pc-base) code os.reverse p
    (by rw [Vector.length_toList];rfl) _ _ _ g (ordinalValue p g) parsed window.bytes hit slots
    (mountedReadable s bs cs ext work g a d retained) ((num _).trans window.start) ((num _).trans window.size)
  simpa only [ControlBranch.correct,Nat.add_sub_of_le origin,List.reverse_reverse] using step

end RegScript.NanoBase.WalkSite
