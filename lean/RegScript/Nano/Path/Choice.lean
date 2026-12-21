import RegScript.Nano.Hashing.SelectHash
import RegScript.Nano.Hashing.HashIndex
import RegScript.Nano.Path.Source
import RegScript.Nano.Values.DigitsAtom

set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk WalkHashOps

private abbrev cs := RawSpend.cells

theorem pathChoice (i : Input s extra) (regions : BorrowedRegions i) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (host : ReleaseMachine.Host) (h a b mode packed sel : UInt8) (pc len tokenWidth : Nat)
    (pos : Positioned (ports s extra) origin pc len os f) (tok : reader i pc len refs.length=.atom tokenWidth (.ordinary h [a,b,mode,packed,sel]))
    (continue_ : ∀ g (pre idx : Bytes) (t : ReleaseMachine.State),holds i refs os g t → t.code=[] →
      Positioned (ports s extra) origin pc len os g → pre.length≤520 → idx.length≤8 → VM.unsigned idx<256^(1+packed.toNat/32) →
      Prefix (hashArea s extra) g pre → valueOf ((data (hashArea s extra)).inside indexRow) g=idx →
      Option.Rel (holds i refs os) (eval (pathNode (PresentedExecution.ports s cs extra) (hashArea s extra) (by decide) (hashCharge s extra)
        sel.toNat (h.toNat%16) pre.length idx.length (1+packed.toNat/32) (1+packed.toNat%32) (mode.toNat%128) (mode.toNat/128)) g)
        (pathInput host os (h.toNat%16) mode packed sel pre idx t)) :
    let p := PresentedExecution.ports s cs extra
    let w := hashArea s extra
    Option.Rel (holds i refs os) (eval (WalkHashOps.path p w (by decide) (hashCharge s extra) (h.toNat%16) pc tokenWidth) f)
      ((ReleaseMachine.source os.head? a {st with code:=[b,mode,packed,sel]}).bind fun x =>
        (ReleaseMachine.source os.head? b {x.2 with code:=[mode,packed,sel]}).bind fun y =>
          pathInput host os (h.toNat%16) mode packed sel x.1 y.1 {y.2 with code:=[]}) := by
  intro p w
  let row := (data w).inside temp
  let index_ := (data w).inside indexRow
  let buf := (data w).inside buffer
  obtain ⟨extent,input⟩ := ordinaryPins i refs os f st old tok
  have first : octet f ((ports s extra).bytes (pc+1))=a := input 1 (by simp)
  rw [WalkHashOps.path,if_pos (show tokenWidth=6 from extent)]
  erw [TapeInvocation.selectWord _ 255 a.toNat _ f (congrArg UInt8.toNat first) (by have := a.toNat_lt;omega)]
  let start := {st with code:=[b,mode,packed,sel]}
  let getIndex := fun (pre : Bytes) (t : ReleaseMachine.State) =>
    (ReleaseMachine.source os.head? b {t with code:=[mode,packed,sel]}).bind fun y =>
      pathInput host os (h.toNat%16) mode packed sel pre y.1 {y.2 with code:=[]}
  apply selectHash i regions temp refs os f start a (framedCode i refs os f st old _) pos _ getIndex (holds i refs os)
  intro g pre t got prefixValue held placed _
  have preFits := (sourceResult start old.1.fits os.head? a pre t got).1
  have acc : TapeInvocation.readWord g (rowSize row.pin)=pre.length := (value_length row g).trans (congrArg List.length prefixValue)
  erw [TapeInvocation.selectWord _ 520 pre.length _ g acc preFits]
  have initial : WalkSegments.Encoded buf g [] := by intro j bad;simp at bad
  obtain ⟨y,appended,assembled,keep⟩ := WalkSegments.append_eq row buf (before_symm _ _ (embedding_before (data w) buffer temp bufferTemp))
    [] pre g 520 _ initial prefixValue preFits ⟨by simp;omega,by simpa using preFits⟩
  simp only [List.length_nil,List.nil_append] at appended assembled
  rw [appended]
  have fixed : ∀ j,w.localPin j=none → y j=g j := fun j off => keep j (by
    change ((w.localPin j).bind _).bind _=none;rw [off];rfl)
  have ready := hashPosition s extra g y fixed placed
  have live := hashState i regions refs os g y t held fixed
  have tape := (ordinaryPins i refs os y t live tok).2
  have ib : octet y ((ports s extra).bytes (pc+2))=b := tape 2 (by simp)
  erw [TapeInvocation.selectWord _ 255 b.toNat _ y (congrArg UInt8.toNat ib) (by have := b.toNat_lt;omega)]
  let second := {t with code:=[mode,packed,sel]}
  dsimp only [getIndex]
  apply selectHash i regions indexRow refs os y second b (framedCode i refs os y t live _) ready _
    (fun idx u => pathInput host os (h.toNat%16) mode packed sel pre idx {u with code:=[]}) (holds i refs os)
  intro z idx u chosen captured current positioned unchanged
  have bound := (sourceResult second live.1.fits os.head? b idx u chosen).1
  have pref : Prefix w z pre := keepPrefix ((prefix_encoded w y pre).mpr assembled) (unchanged buffer bufferIndex)
  have read : TapeInvocation.readWord z (rowSize index_.pin)=idx.length := (value_length index_ z).trans (congrArg List.length captured)
  erw [cappedWord _ 8 idx.length _ z read]
  by_cases indexBytes : idx.length≤8
  · rw [if_pos indexBytes]
    have operands := (ordinaryPins i refs os z u current tok).2
    have mode_ : octet z ((ports s extra).bytes (pc+3))=mode := operands 3 (by simp)
    have packed_ : octet z ((ports s extra).bytes (pc+4))=packed := operands 4 (by simp)
    have sel_ : octet z ((ports s extra).bytes (pc+5))=sel := operands 5 (by simp)
    erw [TapeInvocation.selectWord _ 255 mode.toNat _ z (congrArg UInt8.toNat mode_) (by have := mode.toNat_lt;omega),
      TapeInvocation.selectWord _ 255 packed.toNat _ z (congrArg UInt8.toNat packed_) (by have := packed.toNat_lt;omega),
      TapeInvocation.selectWord _ 255 sel.toNat _ z (congrArg UInt8.toNat sel_) (by have := sel.toNat_lt;omega),
      allZero_eq index_ z idx captured bound]
    by_cases numeric : VM.unsigned idx<256^(1+packed.toNat/32)
    · rw [if_pos numeric]
      exact continue_ z pre idx {u with code:=[]} (framedCode i refs os z u current []) rfl positioned preFits indexBytes numeric pref captured
    · rw [if_neg numeric,pathInput,if_neg (by simp [numeric])];exact .none
  · rw [if_neg indexBytes,pathInput,if_neg (by simp [indexBytes])];exact .none

end RegScript.NanoBase.MountedTrace
