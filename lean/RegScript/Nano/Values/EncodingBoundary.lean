import RegScript.Nano.Values.EncodingAtom
import RegScript.Nano.Values.EncodingReject

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkEncoding
open RowEncoding MountedTrace OperandFrame CandidateProbe PresentedExecution TapeWalk TapeRefinement ControlBranch
private abbrev cs := RawSpend.cells

private theorem readSome {a : Option α} {b : Option β} (rel : Option.Rel r a b) (g : α) (hit : a=some g) :
    ∃ t,r g t := by
  cases rel with
  | none => contradiction
  | some ok => cases hit;exact ⟨_,ok⟩

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells ControlBranch.eval

theorem invalidAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st) (regions : BorrowedRegions i)
    (host : ReleaseMachine.Host) (head sel fmt : UInt8) (pack : Bool) (pc len w ifs off : Nat)
    (pos : Positioned (MountedTrace.ports s extra) origin pc len os f) (group : head.toNat/16=11) (big : 2<fmt.toNat)
    (tok : reader i pc len refs.length=.atom w (.ordinary head [if pack then 46 else 45,sel,fmt])) :
    Option.Rel (holds i refs os)
      (eval (atom (MountedTrace.ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os off head [if pack then 46 else 45,sel,fmt] st) := by
  let k : UInt8 := if pack then 46 else 45
  let code := (MountedTrace.ports s extra).bytes
  have kind : k.toNat=if pack then 46 else 45 := by cases pack <;> rfl
  have range : 44≤k.toNat ∧ k.toNat≤46 := by rw [kind];cases pack <;>decide
  obtain ⟨width,bytes⟩ := ordinaryPins i refs os f st old tok
  have head_ : octet f (code pc)=head := by simpa using bytes 0 (by simp)
  have kd : octet f (code (pc+1))=k := bytes 1 (by simp)
  have tag : octet f (code (pc+2))=sel := bytes 2 (by simp)
  rw [dispatch s extra ops defs call refs f head k pc w ifs group range head_ kd,kind,show w=4 from width,
    invalidSource pack host os off head sel fmt st group big old.1.fits,invalidPlan _ _ _ _ _ _ _ _ _ pack sel fmt big f tag]
  · exact .none
  · intro g hit
    have read := readTemp i refs os f st sel old pos regions.meter regions.arithmetic
    dsimp only at read
    have rows : rowTemp s 64 cs (workspace extra)=WalkEqual.row s extra false := by
      simp only [WalkEqual.row,rowTemp,Bool.false_eq_true,if_false]
    rw [rows] at read
    obtain ⟨⟨_,t⟩,_,held⟩ := readSome read g hit
    obtain ⟨_,tape⟩ := ordinaryPins i refs os g t held tok
    exact tape 3 (by simp)

theorem scannedAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st) (regions : BorrowedRegions i)
    (host : ReleaseMachine.Host) (head k : UInt8) (args : Bytes) (pc len w ifs off : Nat)
    (pos : Positioned (MountedTrace.ports s extra) origin pc len os f) (group : head.toNat/16=11) (lo : 44≤k.toNat) (hi : k.toNat≤46)
    (width : args.length=if k.toNat=44 then 1 else 2)
    (tok : reader i pc len refs.length=.atom w (.ordinary head (k::args))) :
    Option.Rel (holds i refs os)
      (eval (atom (MountedTrace.ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os off head (k::args) st) := by
  have good := atomStep (origin:=origin) i ops defs call refs os f st old regions host head
  have bad := invalidAtom (origin:=origin) i ops defs call refs os f st old regions host head
  have kinds : k=44 ∨ k=45 ∨ k=46 := by
    have disj : k.toNat=44 ∨ k.toNat=45 ∨ k.toNat=46 := by omega
    rcases disj with a|a|a
    · exact .inl (UInt8.toNat_inj.mp a)
    · exact .inr (.inl (UInt8.toNat_inj.mp a))
    · exact .inr (.inr (UInt8.toNat_inj.mp a))
  rcases kinds with rfl|ks
  · rcases args with _|⟨a,_|⟨b,bs⟩⟩ <;> simp at width
    exact good a .compact pc len w ifs off pos group tok
  · have size : args.length=2 := by rcases ks with rfl|rfl <;> exact width
    rcases args with _|⟨a,_|⟨fmt,_|⟨b,bs⟩⟩⟩ <;> simp at size
    by_cases big : 2<fmt.toNat
    · rcases ks with rfl|rfl
      · exact bad a fmt false pc len w ifs off pos group big tok
      · exact bad a fmt true pc len w ifs off pos group big tok
    · obtain ⟨format_,rfl⟩ : ∃ form : Format,form.code=fmt := by
        have all : fmt.toNat=0 ∨ fmt.toNat=1 ∨ fmt.toNat=2 := by omega
        rcases all with h|h|h
        · exact ⟨.signed,(UInt8.toNat_inj.mp h).symm⟩
        · exact ⟨.little,(UInt8.toNat_inj.mp h).symm⟩
        · exact ⟨.big,(UInt8.toNat_inj.mp h).symm⟩
      rcases ks with rfl|rfl
      · exact good a (.unpack format_) pc len w ifs off pos group tok
      · exact good a (.pack format_) pc len w ifs off pos group tok

end RegScript.NanoBase.WalkEncoding
