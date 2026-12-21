import RegScript.Nano.Bank.Ages

set_option maxRecDepth 8192

namespace RegScript.NanoBase.OperandFrame.StoreFrame

private theorem presentPin (id : Fin bs) (cs : Nat) : (bank id cs).present=(bankConfig id cs).pin 0 := rfl
private theorem variablePin (id : Fin bs) (cs : Nat) : (bank id cs).variableWidth=(bankConfig id cs).pin 1 := rfl
private theorem widthPin (id : Fin bs) (cs : Nat) (j : Fin 10) :
    (bank id cs).width j=(bankConfig id cs).pin ⟨2+j.val,by have := j.isLt; omega⟩ :=
  by apply Fin.ext; change _*Width+2+j.val=_*Width+0+(2+j.val); omega
private theorem capacityPin (id : Fin bs) (cs : Nat) (j : Fin 64) :
    (bank id cs).capacity j=(bankConfig id cs).pin ⟨76+j.val,by have := j.isLt; omega⟩ :=
  by apply Fin.ext; change _*Width+76+j.val=_*Width+0+(76+j.val); omega

structure PushView (state : Layout (size bs cs) m) (id : Fin bs) (used : Nat) (f g : Frame m) : Prop where
  regs : ∀ i,((store bs cs).register i).get (state.get g)=((store bs cs).register i).get (state.get f)
  has : ∀ b,state.get g (bank b cs).present=state.get f (bank b cs).present
  variableWidth : ∀ b,state.get g (bank b cs).variableWidth=state.get f (bank b cs).variableWidth
  width : ∀ b,number (state.get g) (bank b cs).width=number (state.get f) (bank b cs).width
  capacity : ∀ b,number (state.get g) (bank b cs).capacity=number (state.get f) (bank b cs).capacity
  count : ∀ b,b≠id → (bank b cs).count.get (state.get g)=(bank b cs).count.get (state.get f)
  slots : ∀ b (i : Fin cs),b≠id ∨ used≤i.val →
    ((bank b cs).slots i).get (state.get g)=((bank b cs).slots i).get (state.get f)

/-- Only the selected bank count and its first used age rows are
mutable. All 140 header bits of every other bank are preserved,
including its capacity, descriptor and live count. -/
theorem mutation_view (state : Layout (size bs cs) m) (id : Fin bs) (used : Nat) (f g : Frame m)
    (keep : ∀ j : Fin (size bs cs), (bank id cs).count.localPin j=none →
      (∀ i : Fin cs,i.val<used → ((bank id cs).slots i).localPin j=none) → state.get g j=state.get f j) :
    PushView state id used f g := by
  have header (b : Fin bs) (j : Fin 140) (r : Fin (size bs cs)) (pin : r=(bankConfig b cs).pin j)
      (clear : unrelated (store bs cs) b r) : state.get g r=state.get f r := by
    by_cases same : b=id
    · subst id; exact keep r clear.2.1 (fun i _ => clear.2.2 i)
    · rw [pin]; exact keep _ (config_count_off b id cs same j) (fun i _ => before_symm _ _ (config_slot id b i) j)
  have numeric {w : Nat} (p : Fin w → Fin (size bs cs)) (same : ∀ i,state.get g (p i)=state.get f (p i)) :
      number (state.get g) p=number (state.get f) p :=
    congrArg (fun v : Frame w => (CandidateProbe.bits v).toNat) (funext same)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; funext j; exact keep _ (register_count_before i id cs j) (fun k _ => register_slot_before i id k j)
  · intro b; exact header b 0 _ (presentPin b cs) (present_free b cs)
  · intro b; exact header b 1 _ (variablePin b cs) (variable_free b cs)
  · intro b; exact numeric _ (fun i => header b _ _ (widthPin b cs i) (width_free b cs i))
  · intro b; exact numeric _ (fun i => header b _ _ (capacityPin b cs i) (capacity_free b cs i))
  · intro b ne; funext j; change state.get g ((bank b cs).count.pin j)=state.get f ((bank b cs).count.pin j)
    rw [count_config b cs j]
    let p : Fin 140 := ⟨12+j.val,by have := j.isLt; omega⟩
    exact keep ((bankConfig b cs).pin p) (config_count_off b id cs ne p)
      (fun i _ => before_symm ((bank id cs).slots i) (bankConfig b cs) (config_slot id b i) p)
  · intro b i away; funext j; apply keep _ (slot_count_off b id i j)
    intro k hk
    rcases away with other|notUsed
    · exact banks_slots b id i k other j
    · by_cases other : b=id
      · subst b; exact slots_before _ i k (fun eq => by subst k; omega) j
      · exact banks_slots b id i k other j

theorem insertion_view (state : Layout (size bs cs) m) (id : Fin bs) (used : Nat) (src : Layout Width m) (f g : Frame m)
    (change_ : WalkBank.Insertion src (state.inside (bank id cs).count) (WalkBank.rows state (bank id cs) used) used f g) :
    PushView state id used f g := by
  apply mutation_view state id used f g
  intro j count slots
  exact WalkBank.keep_pin state (bank id cs) src used f g change_ _ (by simp [Layout.inside,state.read_pin,count])
      (fun i hi => by simp [Layout.inside,state.read_pin,slots i hi])

end RegScript.NanoBase.OperandFrame.StoreFrame
