import RegScript.Nano.Walk.Value
import RegScript.Nano.Storage.StoreWriteLayout

namespace RegScript.NanoBase.OperandFrame.StoreFrame
open ReleaseMachine BankProgram

/-- A register mutation preserves every bank header, live pin and value,
including all banks beyond the eight short selector IDs. -/
theorem after_register (bs cs : Nat) (f : Frame (size bs cs)) (st : State)
    (ok : StoreHolds (store bs cs) f st) (dst : Fin 15) (row : Frame Width) :
    StoreHolds (store bs cs) (((store bs cs).register dst).put f row)
      {st with registers := fun r => if r.val=dst.val then decodeRow 520 row else st.registers r} := by
  let d := (store bs cs).register dst
  let g := d.put f row
  have keep (j : Fin (size bs cs)) (h : d.localPin j=none) : g j=f j := by simp [g,Layout.put,h]
  have slice {k : Nat} (p : Layout k (size bs cs)) (off : before p d) : p.get g=p.get f := by
    funext j; exact keep _ (off j)
  have num {k : Nat} (bits : Fin k → Fin (size bs cs)) (off : ∀ i,d.localPin (bits i)=none) : number g bits=number f bits := by
    apply congrArg (fun v : Frame k => (CandidateProbe.bits v).toNat)
    funext i; exact keep _ (off i)
  have slots (b : Fin bs) (i : Fin cs) := slice ((bank b cs).slots i) (before_symm _ _ (register_slot_before dst b i))
  refine ⟨?_,?_,?_,?_,?_,?_,ok.room,?_,?_⟩
  · intro r; by_cases same : r=dst
    · subst r; simp [valueOf]
    · have ne : r.val≠dst.val := fun e => same (Fin.ext e)
      change valueOf ((store bs cs).register r) g=if r.val=dst.val then _ else _
      rw [if_neg ne]
      exact (congrArg (decodeRow 520) (slice _ (registers_before bs cs r dst same))).trans (ok.reg r)
  · intro b; exact (keep _ ((present_free b cs).1 dst)).trans (ok.installed b)
  · intro b v h
    exact (num _ (before_symm _ _ (register_count_before dst b cs))).trans (ok.count b v h)
  · intro b v h; exact (num _ fun i => (capacity_free b cs i).1 dst).trans (ok.capacity b v h)
  · intro b v h; exact (num _ fun i => (width_free b cs i).1 dst).trans (ok.width b v h)
  · intro b v h; exact (keep _ ((variable_free b cs).1 dst)).trans (ok.variableWidth b v h)
  · intro b v h i; exact (congrFun (slots b i) live).trans (ok.occupied b v h i)
  · intro b v h i hi; exact (congrArg (decodeRow 520) (slots b i)).trans (ok.value b v h i hi)

end RegScript.NanoBase.OperandFrame.StoreFrame

namespace RegScript.NanoBase.WalkValue
open ReleaseMachine ControlBranch OperandFrame

/-- Run the actual walker destination arm. The returned physical frame
represents the full post-write register and bank store of the release VM. -/
theorem write_register (state : Layout (StoreFrame.size bs cs) m) (scratch : Layout Width m) (stack : 0<bs)
    (dst : Fin 15) (f : Frame m) (st : State) (holds : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (off : before scratch state) (bounded : (valueOf scratch f).length≤520) :
    ∃ g next,eval (write state scratch stack dst.val) f=some g ∧
      ReleaseMachine.write dst.val (valueOf scratch f) st=some ((),next) ∧
      StoreHolds (StoreFrame.store bs cs) (state.get g) next ∧
      ∀ j,(state.inside ((StoreFrame.store bs cs).register dst)).localPin j=none → g j=f j := by
  let reg := (StoreFrame.store bs cs).register dst
  let r := state.inside reg
  let g := r.put f (scratch.get f)
  let next := {st with registers := fun i => if i.val=dst.val then valueOf scratch f else st.registers i}
  have apart : before scratch r := outside_embedding state reg scratch off
  refine ⟨g,next,?_,?_,?_,?_⟩
  · simp only [write,dif_pos dst.isLt,Layout.eval_loadPlan]; exact Layout.load_all scratch r apart _ f
  · have small := dst.isLt
    simp [ReleaseMachine.write,show dst.val≠15 by omega,small,bounded,guard,next]
    rfl
  · simp only [g,r,Layout.inside_put,Layout.get_put]
    exact StoreFrame.after_register bs cs _ _ holds dst _
  · intro j h; change r.localPin j=none at h; change r.put f _ j=_; rw [Layout.put,h]

end RegScript.NanoBase.WalkValue
