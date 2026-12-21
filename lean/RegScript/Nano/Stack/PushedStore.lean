import RegScript.Nano.Stack.PushGeometry

namespace RegScript.NanoBase.OperandFrame.StoreFrame
open ReleaseMachine

/-- A single bank value-list mutation may touch its count and live rows.
Recover the complete store from its selected-bank age and count observations. -/
theorem after_mutation (state : Layout (size bs cs) m) (id : Fin bs)
    (f g : Frame m) (st : State) (v : Bank) (values : List Bytes) (used : Nat)
    (rep : StoreHolds (store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v)
    (fits : values.length≤v.shape.capacity) (post : PushView state id used f g)
    (count : number (state.get g) (bank id cs).count.pin=values.length)
    (readAges : ∀ i : Fin cs,(bank id cs).atAge (state.get g) i=values.reverse[i.val]?) :
    StoreHolds (store bs cs) (state.get g) {st with banks := st.banks.set id.val {v with values}} := by
  let new := {v with values}
  let next := {st with banks := st.banks.set id.val new}
  let alloc := rep.room id v has
  have valid : id.val<st.banks.length := by
    by_cases inRange : id.val<st.banks.length
    · exact inRange
    · rw [List.getElem?_eq_none (by omega)] at has; contradiction
  have sameBank : next.banks[id.val]?=some new := List.getElem?_set_self valid
  have other (b : Fin bs) (ne : b≠id) : next.banks[b.val]?=st.banks[b.val]? :=
    List.getElem?_set_ne (fun e => ne (Fin.ext e.symm))
  have original (b : Fin bs) (target : Bank) (seen : next.banks[b.val]?=some target) :
      ∃ old,st.banks[b.val]?=some old ∧ old.shape=target.shape := by
    by_cases eq : b=id
    · subst b; rw [sameBank] at seen; cases seen; exact ⟨v,has,rfl⟩
    · exact ⟨target,(other b eq).symm.trans seen,rfl⟩
  have ages (b : Fin bs) (x : Bank) (seen : next.banks[b.val]?=some x) (i : Fin cs) :
      (bank b cs).atAge (state.get g) i=x.values.reverse[i.val]? := by
    by_cases eq : b=id
    · subst b; rw [sameBank] at seen; cases seen; exact readAges i
    · have old := rep.ageAt b x ((other b eq).symm.trans seen) i
      have kept := post.slots b i (.inl eq)
      change (bank b cs).atAge (state.get f) i=_ at old
      rw [←old]
      unfold BankRegion.atAge
      rw [show state.get g (((bank b cs).slots i).pin live)=state.get f (((bank b cs).slots i).pin live) from congrFun kept live]
      simp [valueOf,kept]
  change StoreHolds (store bs cs) (state.get g) next
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; exact (congrArg (BankProgram.decodeRow 520) (post.regs i)).trans (rep.reg i)
  · intro b
    change state.get g (bank b cs).present=next.banks[b.val]?.isSome
    rw [post.has b,show state.get f (bank b cs).present=st.banks[b.val]?.isSome from rep.installed b]
    by_cases eq : b=id
    · subst b; rw [has,sameBank]; rfl
    · rw [other b eq]
  · intro b x seen
    by_cases eq : b=id
    · subst b; rw [sameBank] at seen; cases seen; change number (state.get g) (bank id cs).count.pin=new.values.length
      exact count
    · exact (congrArg (fun a : Frame 64 => (CandidateProbe.bits a).toNat) (post.count b eq)).trans (rep.count b x ((other b eq).symm.trans seen))
  · intro b x seen; obtain ⟨old,yes,h⟩ := original b x seen
    exact (post.capacity b).trans ((rep.capacity b old yes).trans (congrArg BankStorage.Shape.capacity h))
  · intro b x seen; obtain ⟨old,yes,h⟩ := original b x seen
    exact (post.width b).trans ((rep.width b old yes).trans (congrArg BankStorage.Shape.width h))
  · intro b x seen; obtain ⟨old,yes,h⟩ := original b x seen
    exact (post.variableWidth b).trans ((rep.variableWidth b old yes).trans (congrArg BankStorage.Shape.isVariable h))
  · intro b x seen; by_cases eq : b=id
    · subst b; rw [sameBank] at seen; cases seen
      exact ⟨fits,alloc.2⟩
    · exact rep.room b x ((other b eq).symm.trans seen)
  · intro b x seen i; exact (age_observes _ _ x i (ages b x seen i)).1
  · intro b x seen i hi; exact (age_observes _ _ x i (ages b x seen i)).2 hi

/-- Append into any installed bank. The complete store represents the
post-push release machine, including all other banks and stale slots. -/
theorem after_push (state : Layout (size bs cs) m) (id : Fin bs) (src : Layout Width m)
    (f g : Frame m) (st : State) (v : Bank) (rep : StoreHolds (store bs cs) (state.get f) st)
    (has : st.banks[id.val]?=some v) (space : v.values.length<v.shape.capacity)
    (ins : WalkBank.Insertion src (state.inside (bank id cs).count)
      (WalkBank.rows state (bank id cs) (v.values.length+1)) (v.values.length+1) f g) :
    StoreHolds (store bs cs) (state.get g)
      {st with banks := st.banks.set id.val {v with values := v.values++[valueOf src f]}} := by
  let alloc := rep.room id v has
  have bound : v.values.length+1≤cs := Nat.le_trans space alloc.2.2.1
  have post := insertion_view state id (v.values.length+1) src f g ins
  have count : number (state.get g) (bank id cs).count.pin=v.values.length+1 := by
    have cap64 := (CandidateProbe.bits (fun j => state.get f ((bank id cs).capacity j))).isLt
    change number (state.get f) (bank id cs).capacity<2^64 at cap64
    rw [show number (state.get f) (bank id cs).capacity=v.shape.capacity from rep.capacity id v has] at cap64
    apply number_of _ _ _ (by omega)
    intro i; exact congrFun ins.length i
  have readAges := pushed_ages state id st f g src v rep has bound ins (fun i hi => post.slots id i (.inr hi))
  apply after_mutation state id f g st v _ _ rep has _ post _ readAges
  · simp; omega
  · simpa using count

end RegScript.NanoBase.OperandFrame.StoreFrame
