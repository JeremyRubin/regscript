import RegScript.Nano.Hashing.SelectHash
import RegScript.Nano.Hashing.HashIndex
import RegScript.Nano.Values.DigitsAtom

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch TapeRefinement TapeWalk WalkHashOps

private abbrev cs := RawSpend.cells

/-- Read both selectors before the numeric guard. On a successful
guard the original state is still in the node row and the cursor is
positioned for the variable prefix. -/
theorem chainChoice (i : Input s extra) (regions : BorrowedRegions i) (refs os)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (h stateSel startSel stop packed count : UInt8) (tags : Bytes) (pc len width : Nat)
    (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom width (.ordinary h (stateSel::startSel::stop::packed::count::tags)))
    (physical : Nat → Nat → Nat → Plan (M s extra))
    (model : Bytes → Nat → ReleaseMachine.State → Option α) (edge : Frame (M s extra) → α → Prop)
    (continue_ : ∀ z state first t,holds i refs os z t → t.code=count::tags → Positioned (ports s extra) origin pc len os z →
      valueOf ((data (hashArea s extra)).inside node) z=state → first≤stop.toNat → state.length=1+packed.toNat%32 →
      Option.Rel edge (eval (physical first stop.toNat packed.toNat) z) (model state first t)) :
    let area := hashArea s extra
    let a := (data area).inside node
    let b := (data area).inside indexRow
    let tape := (ports s extra).bytes
    let p := PresentedExecution.ports s cs extra
    Option.Rel edge (eval (.word (tape (pc+1)) 255 (fun x => WalkValue.source p.store a (by decide) p.fee x
      (.word (tape (pc+2)) 255 (fun y => WalkValue.source p.store b (by decide) p.fee y
        (.word (rowSize b.pin) 8 (fun n => lowByte b n (fun first =>
          .word (tape (pc+3)) 255 (fun stop => .word (tape (pc+4)) 255 (fun packed =>
            .word (rowSize a.pin) (1+packed%32) (fun n => if n≠1+packed%32 ∨ stop<first then WalkValue.fail else physical first stop packed)))))))))) f)
      ((ReleaseMachine.source os.head? stateSel {st with code:=startSel::stop::packed::count::tags}).bind fun x =>
        (ReleaseMachine.source os.head? startSel {x.2 with code:=stop::packed::count::tags}).bind fun y =>
          if y.1.length≤8 ∧ VM.unsigned y.1≤stop.toNat ∧ x.1.length=1+packed.toNat%32 then
            model x.1 (VM.unsigned y.1) {y.2 with code:=count::tags} else none) := by
  intro area a b tape p
  have args := (ordinaryPins i refs os f st old tok).2
  have byte : octet f (tape (pc+1))=stateSel := args 1 (by simp)
  rw [TapeInvocation.selectWord _ 255 stateSel.toNat _ f (congrArg UInt8.toNat byte) (by have := stateSel.toNat_lt;omega)]
  let start := {st with code:=startSel::stop::packed::count::tags}
  let check := fun (x y : Bytes) (u : ReleaseMachine.State) =>
    if y.length≤8 ∧ VM.unsigned y≤stop.toNat ∧ x.length=1+packed.toNat%32 then
      model x (VM.unsigned y) {u with code:=count::tags} else none
  let readIndex := fun (x : Bytes) (t : ReleaseMachine.State) =>
    (ReleaseMachine.source os.head? startSel {t with code:=stop::packed::count::tags}).bind (fun q => check x q.1 q.2)
  apply selectHash i regions node refs os f start stateSel (framedCode i refs os f st old _) pos _ readIndex edge
  intro g state t _ value held placed _
  have args := (ordinaryPins i refs os g t held tok).2
  have sel : octet g (tape (pc+2))=startSel := args 2 (by simp)
  rw [TapeInvocation.selectWord _ 255 startSel.toNat _ g (congrArg UInt8.toNat sel) (by have := startSel.toNat_lt;omega)]
  let second := {t with code:=stop::packed::count::tags}
  dsimp only [readIndex]
  apply selectHash i regions indexRow refs os g second startSel (framedCode i refs os g t held _) placed _ (check state) edge
  intro z index u got fetched live ready keep
  dsimp only [check]
  have stayed : valueOf a z=state := (congrArg (BankProgram.decodeRow 520) (keep node nodeIndex)).trans value
  have acc : TapeInvocation.readWord z (rowSize a.pin)=state.length := (value_length a z).trans (congrArg List.length stayed)
  have number : TapeInvocation.readWord z (rowSize b.pin)=index.length := (value_length b z).trans (congrArg List.length fetched)
  have small := (sourceResult second held.1.fits os.head? startSel index u got).1
  have args := (ordinaryPins i refs os z u live tok).2
  have sv : octet z (tape (pc+3))=stop := args 3 (by simp)
  have pv : octet z (tape (pc+4))=packed := args 4 (by simp)
  rw [cappedWord _ 8 index.length _ z number]
  by_cases bytes : index.length≤8
  · rw [if_pos bytes,lowByte_eq b z index fetched small]
    by_cases within : VM.unsigned index<256
    · rw [if_pos within,TapeInvocation.selectWord _ 255 stop.toNat _ z (congrArg UInt8.toNat sv) (by have := stop.toNat_lt;omega),
          TapeInvocation.selectWord _ 255 packed.toNat _ z (congrArg UInt8.toNat pv) (by have := packed.toNat_lt;omega),
          cappedWord _ (1+packed.toNat%32) state.length _ z acc]
      by_cases extent : state.length=1+packed.toNat%32
      · rw [if_pos (Nat.le_of_eq extent)]
        by_cases range : VM.unsigned index≤stop.toNat
        · rw [if_neg (by omega),if_pos ⟨bytes,range,extent⟩]
          exact continue_ z state _ {u with code:=count::tags} (framedCode i refs os z u live _) rfl ready stayed range extent
        · rw [if_pos (.inr (by omega)),if_neg (by simp [range])];exact .none
      · rw [if_neg (show ¬(index.length≤8 ∧ VM.unsigned index≤stop.toNat ∧ state.length=1+packed.toNat%32) from fun h => extent h.2.2)]
        split <;> first | rw [if_pos (.inl extent)];exact .none | exact .none
    · rw [if_neg within,if_neg (by have := stop.toNat_lt;omega)];exact .none
  · rw [if_neg bytes,if_neg (by simp [bytes])];exact .none

end RegScript.NanoBase.MountedTrace
