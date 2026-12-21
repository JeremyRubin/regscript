import RegScript.Nano.Mounted.Encoding
import RegScript.Nano.Stack.StackOperand
import RegScript.Nano.Control.AtomBytes

set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace RegScript.NanoBase.WalkEncoding
open RowEncoding MountedTrace OperandFrame CandidateProbe PresentedExecution TapeWalk TapeRefinement ControlBranch
private abbrev cs := RawSpend.cells

private def formatStep (op : Op) (wire : Fin 8 → Fin m) (work : Op → Plan m) : Plan m :=
  match op with
  | .compact => work .compact
  | .pack _ => .word wire 2 fun n => work (.pack (if n=0 then .signed else if n=1 then .little else .big))
  | .unpack _ => .word wire 2 fun n => work (.unpack (if n=0 then .signed else if n=1 then .little else .big))

private theorem formatStep_eq (op : Op) (wire : Fin 8 → Fin m) (work : Op → Plan m) (g : Frame m)
    (tape : ∀ fmt,op=.pack fmt ∨ op=.unpack fmt → octet g wire=fmt.code) :
    eval (formatStep op wire work) g=eval (work op) g := by
  cases op with
  | compact => rfl
  | pack fmt =>
    have read := tape fmt (.inl rfl)
    rw [formatStep,TapeInvocation.selectWord wire 2 fmt.code.toNat _ g (congrArg UInt8.toNat read) (by cases fmt <;> decide)]
    cases fmt <;> rfl
  | unpack fmt =>
    have read := tape fmt (.inr rfl)
    rw [formatStep,TapeInvocation.selectWord wire 2 fmt.code.toNat _ g (congrArg UInt8.toNat read) (by cases fmt <;> decide)]
    cases fmt <;> rfl

private theorem beginPlan (st : Layout (StoreFrame.size bs cells) m) (l r : Layout Width m) (disjoint : before l r)
    (short : 8≤bs) (fee : Nat → Body m) (code : UlebSelect.BytePins m) (dst pc : Nat) (op : Op) (sel : UInt8)
    (f : Frame m) (hit : octet f (code (pc+2))=sel) :
    eval (plan st l r disjoint short fee code dst (opcode op).toNat pc (3+(format op).length)) f=
      (eval (WalkValue.source st l short fee sel.toNat (.action .skip)) f).bind
        (eval (.word (rowSize l.pin) 9 fun n => formatStep op (code (pc+3)) (fun kind => kernel st l r disjoint short fee dst kind n))) := by
  have step (k : Nat → Plan m) := TapeInvocation.selectWord (code (pc+2)) 255 sel.toNat k f (congrArg UInt8.toNat hit)
    (by have := sel.toNat_lt;omega)
  cases op <;> simp only [plan,opcode,format,List.length_cons,List.length_nil] <;>
    simp only [show (44 : UInt8).toNat=44 from rfl,show (45 : UInt8).toNat=45 from rfl,show (46 : UInt8).toNat=46 from rfl,
      Nat.reduceEqDiff,if_true,if_false,Nat.reduceAdd,step,formatStep] <;> rw [WalkValue.source_bind]

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells ControlBranch.eval

theorem dispatch (s : PresentedFrame.Shape) (extra : Nat) (ops : Handlers (M s extra)) (defs : Bool)
    (call : Call (M s extra)) (refs : Ordinals (M s extra)) (f : Frame (M s extra)) (head k : UInt8) (pc w ifs : Nat)
    (group : head.toNat/16=11) (range : 44≤k.toNat ∧ k.toNat≤46)
    (hd : octet f ((MountedTrace.ports s extra).bytes pc)=head) (kd : octet f ((MountedTrace.ports s extra).bytes (pc+1))=k) :
    let ws := workspace extra
    let left := WalkEqual.row s extra false
    let right := WalkEqual.row s extra true
    let fee := fun n => PresentedWalk.cost s 64 cs ws n 0
    eval (atom (MountedTrace.ports s extra) (PresentedWalk.arms s 64 cs ws (by decide) ops) defs call pc w refs ifs) f=
      eval (plan (MountedSeed.store s extra) left right (WalkEqual.separateRows s extra)
        (by decide) fee (MountedTrace.ports s extra).bytes (head.toNat%16) k.toNat pc w) f := by
  dsimp only
  rw [TapeBytes.policy _ _ _ _ _ _ _ _ f head k hd kd group (.inl (by omega))]
  have kind : ¬WalkArithmetic.handles k.toNat := by dsimp [WalkArithmetic.handles];omega
  simp only [PresentedWalk.arms,if_neg kind,if_pos range,WalkEqual.row,Bool.false_eq_true,if_false,if_true,
    MountedSeed.store,MountedTrace.ports,PresentedWalk.pins]

theorem atomStep (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st) (regions : BorrowedRegions i)
    (host : ReleaseMachine.Host) (head sel : UInt8) (op : Op) (pc len w ifs off : Nat)
    (pos : Positioned (MountedTrace.ports s extra) origin pc len os f) (group : head.toNat/16=11)
    (tok : reader i pc len refs.length=.atom w (.ordinary head (opcode op::sel::format op))) :
    Option.Rel (holds i refs os)
      (eval (atom (MountedTrace.ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os off head (opcode op::sel::format op) st) := by
  let ws := workspace extra
  let left := WalkEqual.row s extra false
  let right := WalkEqual.row s extra true
  let code := (MountedTrace.ports s extra).bytes
  let store := MountedSeed.store s extra
  let fee := fun n => PresentedWalk.cost s 64 cs ws n 0
  let start := {st with code:=format op}
  obtain ⟨width,bytes⟩ := ordinaryPins i refs os f st old tok
  have hd : octet f (code pc)=head := by
    have first := bytes 0 (by simp)
    rw [Nat.add_zero,List.getElem_cons_zero] at first
    exact first
  have kd : octet f (code (pc+1))=opcode op := bytes 1 (by simp)
  have tag : octet f (code (pc+2))=sel := bytes 2 (by simp)
  have range : 44≤(opcode op).toNat ∧ (opcode op).toNat≤46 := by cases op <;> simp [opcode]
  have size : w=3+(format op).length := by simp only [List.length_cons] at width;omega
  rw [dispatch s extra ops defs call refs f head (opcode op) pc w ifs group range hd kd,size]
  rw [beginPlan store left right (WalkEqual.separateRows s extra) (by decide) fee code (head.toNat%16) pc op sel f tag,
    sourceFrame op host os off head sel st group old.1.fits]
  have captured := readTemp i refs os f start sel (framedCode i refs os f st old _) pos regions.meter regions.arithmetic
  dsimp only at captured
  have rows : rowTemp s 64 cs ws=left := by
    simp only [ws,left,WalkEqual.row,rowTemp,Bool.false_eq_true,if_false]
  rw [rows] at captured
  apply thenStep captured
  rintro g ⟨v,t⟩ _ read ⟨value,held⟩
  have bounded := (sourceResult start old.1.fits os.head? sel v t read).1
  have rowValue : valueOf left g=v := value
  have n : number g (rowSize left.pin)=v.length := (value_length left g).trans (congrArg List.length rowValue)
  by_cases small : v.length≤9
  · rw [TapeInvocation.selectWord (rowSize left.pin) 9 v.length _ g n small,formatStep_eq]
    · exact kernelStep i refs os g {t with code:=[]} (framedCode i refs os g t held []) regions op _ v rowValue bounded
    · intro fmt which
      obtain ⟨_,bits_⟩ := ordinaryPins i refs os g t held tok
      rcases which with rfl|rfl <;> exact bits_ 3 (by simp [format])
  · have miss (k : Nat → Plan (M s extra)) : eval (.word (rowSize left.pin) 9 k) g=none := by
      rw [eval]
      change (if number g (rowSize left.pin)≤9 then _ else _)=_
      rw [if_neg (by omega)]
    rw [miss]
    simp only [publish,overWidth op v (by omega)]
    exact .none

end RegScript.NanoBase.WalkEncoding
