import RegScript.NanoPickStage
import RegScript.NanoStackIndex

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open OperandFrame CandidateProbe ControlBranch TapeRefinement TapeWalk PresentedExecution ReleaseMachine

private abbrev cs := RawSpend.cells
private theorem limit : 255≤cs-1 := by decide
set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

private theorem opcode (state : Layout (StoreFrame.size bs cells) m) (tmp : Layout Width m) (short : 8≤bs)
    (bytes : UlebSelect.BytePins m) (fee : Nat → Body m) (h : UInt8) (pc : Nat) (take : Bool) :
    WalkStack.plan state tmp short bytes fee (h.toNat%16) (if take then 24 else 23) pc 3=
      .word (bytes (pc+2)) 255 (fun sel => WalkValue.source state tmp short fee sel
        (WalkStack.index tmp sel (cells-1) (WalkStack.stackAt state tmp short fee take (h.toNat%16)))) := by cases take <;>rfl

/-- At the scanned opcode, PICK and ROLL agree on numeric decoding, both
debits, rejection, and stack or register publication, including aliasing
when a removed value is immediately pushed to the main stack again. -/
theorem pickAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (h : UInt8) (take : Bool) (args : Bytes) (pc len w ifs offset : Nat)
    (header : h.toNat/16=11) (tok : reader i pc len refs.length=.atom w (.ordinary h ((if take then 24 else 23)::args)))
    (pos : Positioned (ports s extra) origin pc len os f)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) (safe : BorrowedSafe i) :
    Option.Rel (holds i refs os)
      (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h ((if take then 24 else 23)::args) st) := by
  let k : UInt8 := if take then 24 else 23
  let state := MountedSeed.store s extra
  let bytes := (ports s extra).bytes
  let tmp := rowTemp s 64 cs (workspace extra)
  let t := {st with code:=[]}
  let fee := fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0
  let tag := octet f (bytes (pc+2))
  let follow := WalkStack.stackAt state tmp (by decide) fee take (h.toNat%16)
  have start := framedCode i refs os f st old []
  have clear (x : Bytes) (v : ReleaseMachine.State) (got : ReleaseMachine.source os.head? tag t=some (x,v)) : v.code=[] := by
    obtain ⟨amount,rfl⟩ := ConditionLoad.sourceFuel 64 cs (by decide) _ t _ (ready i refs os f t start pos) tag x v got
    rfl
  have kind : k.toNat=if take then 24 else 23 := by cases take <;>rfl
  obtain ⟨arg,route⟩ := stackSelector i ops defs call refs os f st old h k args pc len w ifs (by cases take <;>decide) header tok
  rw [route,arg,WalkStack.stackSource host os offset h tag st take header clear]
  change Option.Rel _ (eval (WalkStack.plan state tmp (by decide) bytes fee (h.toNat%16) k.toNat pc 3) f) _
  rw [kind,opcode,TapeInvocation.selectWord _ _ _ _ _ (show number f (bytes (pc+2))=tag.toNat from rfl) (by have := tag.toNat_lt;omega),
    WalkValue.source_bind]
  apply thenStep (readTemp i refs os f t tag start pos safe borrow)
  intro g pair _ seen held
  obtain ⟨x,v⟩ := pair
  rw [WalkStack.index_eq tmp tag (cs-1) follow g t v os.head? x seen held.1 limit,WalkStack.stackResult]
  cases num : ReleaseWords.numeric tag x with
  | none => exact .none
  | some age =>
    simp only [Option.bind_some]
    by_cases fit : age.toNat≤cs-1
    · rw [if_pos fit];exact stackAtAge i refs os g v held.2 _ age.toNat take borrow safe
    · have beyond : cs≤age.toNat := by omega
      rw [if_neg fit,stackTooFar v age.toNat (h.toNat%16) take held.2.1.fits beyond];exact .none

end RegScript.NanoBase.MountedTrace
