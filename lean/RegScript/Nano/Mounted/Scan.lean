import RegScript.Nano.Presented.Scan
import RegScript.Nano.Directory.Refinement
import RegScript.Nano.Scan.Bounds
import RegScript.Nano.Storage.LiveWindow

namespace RegScript.NanoBase.MountedScan
open ReleaseControl DirectorySpans CandidateProbe PresentedScan

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

private abbrev cap := PresentedScan.cap
private abbrev ext := PresentedScan.inputs
private abbrev caller := PresentedScan.host
private abbrev file := PresentedScan.admission

def table (s : PresentedFrame.Shape) := (ScanMachine.tape (cap s) (ext s)).inside (RecordTape.table (cap s))
def registers (s : PresentedFrame.Shape) (a : Frame (PresentedAdmission.size s)) :=
  DirectoryMachine.state (cap s) ((PresentedAdmission.directory s).get a)
private def modeAt (s : PresentedFrame.Shape) := (caller s).pin ((Product.right (PresentedAdmission.size s) 1).pin 0)
private def changeMode (s : PresentedFrame.Shape) (f : Frame (PresentedScan.size s)) (mode : Bool) :=
  fun i => if i=modeAt s then mode else f i

private theorem modeKeeps (s : PresentedFrame.Shape) (f : Frame (PresentedScan.size s)) (mode : Bool) :
    (retained s).get (changeMode s f mode)=(retained s).get f := by
  funext i
  have off : (file s).pin i ≠ (Product.right (PresentedAdmission.size s) 1).pin 0 := by
    intro h; have same := congrArg Fin.val h
    change 0+i.val=PresentedAdmission.size s+0 at same
    have := i.isLt;omega
  have sep : (retained s).pin i≠modeAt s := by
    intro h
    apply off
    change (caller s).pin ((file s).pin i)=(caller s).pin _ at h
    have q := congrArg (caller s).localPin h
    rw [Layout.read_pin,Layout.read_pin] at q
    exact Option.some.inj q
  exact if_neg sep

theorem pinByte (s : PresentedFrame.Shape) (f : Frame (PresentedScan.size s))
    (a : Frame (PresentedAdmission.size s)) (kept : (retained s).get f=a) (i : Fin (cap s)) (j : Fin 8) :
    (caller s).get f ((ports s).program i j)=((registers s a).bytes[i.val]).toBitVec.getLsbD j.val := by
  subst a
  rw [portByte]
  unfold registers DirectoryMachine.state DirectoryFile.view
  rw [Vector.getElem_ofFn]
  exact (octet_at _ (DirectoryFile.dataPin (DirectoryMachine.file (cap s)) i) j).symm

private theorem pinWord (s : PresentedFrame.Shape) (f : Frame (PresentedScan.size s))
    (a : Frame (PresentedAdmission.size s)) (kept : (retained s).get f=a) (r : DirectoryMachine.Row) (i : Fin 32) :
    (caller s).get f ((word s r).pin i)=((registers s a).word r).toNat.testBit i.val := by
  subst a
  have port := congrFun (portWord s f r) i
  apply port.trans
  exact (bits_at ((DirectoryMachine.words (cap s) r).get ((PresentedAdmission.directory s).get ((retained s).get f))) i).symm

/-- Physical selected directory windows retain the entire authenticated
input, descriptors and receipt. Their status agrees with a release scan
limited to the live installed program, regardless of tail padding. -/
theorem window (s : PresentedFrame.Shape) (f : Frame (PresentedScan.size s))
    (a : Frame (PresentedAdmission.size s)) (kept : (retained s).get f=a)
    (live : Bytes) (p : DirectorySpans.Plan) (cost : Nat)
    (report : DirectoryMachine.Reports (live.map UInt8.toFin) p.header (registers s a) (p,cost))
    (valid : BatchPolicy.Valid (p.materialize (live.map UInt8.toFin))) (seg : Segment) (span : Span)
    (pc : span.start=DirectoryMachine.val (registers s a) seg.start)
    (len : span.size=DirectoryMachine.val (registers s a) seg.extent)
    (room : span.start+span.size≤live.length) :
    let backing := (registers s a).bytes.toList
    let d := p.materialize (live.map UInt8.toFin)
    Option.Rel (fun g early => (table s).get g=ProgramFrame.checkedFrame (cap s) (ProgramTokens.source d (seg.mode span.start) backing) seg.definition early ∧
        (retained s).get g=a)
      (run (PresentedScan.window s seg) f)
      (ProgramFrame.accepted (ReleaseControl.scan d (seg.mode span.start) ((live.drop span.start).take span.size))) := by
  let st := registers s a
  let backing := st.bytes.toList
  let g := changeMode s f seg.definition
  let d := p.materialize (live.map UInt8.toFin)
  have kept' : (retained s).get g=a := (modeKeeps s f _).trans kept
  have size : live.length=DirectoryMachine.val st DirectoryMachine.live := by simpa only [List.length_map] using report.input.size
  have pref : backing.take live.length=live := by
    have eq := congrArg (List.map UInt8.ofFin) report.input.data
    simpa [DirectoryMachine.wire,List.map_map,Function.comp_def,backing,st,size] using eq
  have pc32 : span.start<2^32 := pc ▸ (st.word seg.start).isLt
  have len32 : span.size<2^32 := len ▸ (st.word seg.extent).isLt
  have mode : (caller s).get g (ports s).mode=(seg.mode span.start).isSome := by
    have pin : (caller s).get g (ports s).mode=seg.definition := if_pos rfl
    rw [pin];cases seg <;> rfl
  have position : ∀ start, seg.mode span.start = some start → start = span.start := by
    cases seg <;> simp [Segment.mode,Segment.definition,eq_comm]
  have port (r : DirectoryMachine.Row) :
      (PinnedWord.value (word s r).pin ((caller s).get g)).toNat=DirectoryMachine.val st r := by
    change DirectoryMachine.val (registers s ((retained s).get g)) r=_
    rw [kept']
  have loaded : ScanInput.Live (ports s) ((caller s).get g) d := by
    refine { valid := valid
             banks := (port DirectoryMachine.banks).trans report.banks.symm
             routines := ?_
             cursors := ?_
             arities := ?_
             starts := ?_ }
    · exact (port DirectoryMachine.routines).trans
        (report.routines.symm.trans (List.length_map (as:=p.routines) (f:=fun r : Span => r.bytes (live.map UInt8.toFin))).symm)
    · intro i b found
      have active : i.val<p.banks.length := (List.getElem?_eq_some_iff.mp found).choose
      have row := report.descriptors i active
      have equal := Option.some.inj (found.symm.trans row)
      subst b
      exact port (DirectoryMachine.bankRow i 4)
    · intro i arity found
      have active : i.val < (p.descriptors.map ReleaseDirectory.Descriptor.arity).length :=
        (List.getElem?_eq_some_iff.mp found).choose
      rw [List.length_map] at active
      have row := report.arities i active
      exact (port (DirectoryMachine.arityRow i)).trans (Option.some.inj (row.symm.trans found))
    · intro i start found
      change (p.routines.map Span.start)[i.val]? = some start at found
      rw [List.getElem?_map] at found
      obtain ⟨r,atRow,rfl⟩ := Option.map_eq_some_iff.mp found
      have active := (List.getElem?_eq_some_iff.mp atRow).choose
      have row := report.spans i active
      have equal := Option.some.inj (atRow.symm.trans row)
      subst r
      exact port (DirectoryMachine.routineRow i 0)
  have checked := LiveWindow.checked backing live (by simp only [backing,Vector.length_toList]) pref (ports s) d (seg.mode span.start) g
    (word s seg.start).pin (word s seg.extent).pin ⟨span.start,pc32⟩ ⟨span.size,len32⟩ room
    (fun i j => by
      rw [Vector.getElem_toList]
      exact pinByte s g a kept' i j)
    mode loaded position (fun i => (pinWord s g a kept' seg.start i).trans (congrArg (fun z : Nat => z.testBit i.val) pc.symm))
    (fun i => (pinWord s g a kept' seg.extent i).trans (congrArg (fun z : Nat => z.testBit i.val) len.symm))
  have weaken {α β : Type} {x : Option α} {y : Option β} {r q : α → β → Prop}
      (h : Option.Rel r x y) (imp : ∀ v i, r v i → q v i) : Option.Rel q x y := by
    cases h with | none => exact .none | some h => exact .some (imp _ _ h)
  change Option.Rel _ (run (ScanMachine.window (ports s) (word s seg.start).pin (word s seg.extent).pin) g) _
  apply weaken checked
  intro out early h
  have modeEq : (seg.mode span.start).isSome=seg.definition := by cases seg <;> rfl
  exact ⟨by simpa only [modeEq] using! h.1,(congrArg (file s).get h.2).trans kept'⟩

end RegScript.NanoBase.MountedScan
