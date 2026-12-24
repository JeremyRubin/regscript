import RegScript.Nano.Bank.AgeMode

namespace RegScript.NanoBase.WalkBank
open CandidateProbe OperandFrame ReleaseMachine ControlBranch

private theorem word (pins : Fin n → Fin m) (cap : Nat) (next : Nat → Plan m) (f : Frame m) :
    eval (.word pins cap next) f=if number f pins≤cap then eval (next (number f pins)) f else none := rfl

private theorem branch (j : Fin m) (yes no : Plan m) (f : Frame m) :
    eval (.branch j yes no) f=if f j then eval yes f else eval no f := rfl

private theorem relative (state : Layout (StoreFrame.size bs cs) m) (tag : Nat) (ord : Option Nat) (next : Nat → Plan m) (f : Frame m)
    (bounds : ∀ n,ord=some n → n<256)
    (ordinal : (if state.get f (StoreFrame.ordinalPresent bs cs) then some (number f fun j => state.pin (StoreFrame.ordinal bs cs j)) else none)=ord) :
    let choose := fun i => if tag<128 then next (tag-64+i) else if tag<192 then
      if i≤tag-128 then next (tag-128-i) else (.action .reject) else
      if 208≤tag ∧ tag<240 then next (tag-208+2*i) else (.action .reject)
    eval (.branch (state.pin (StoreFrame.ordinalPresent bs cs))
      (.word (fun j => state.pin (StoreFrame.ordinal bs cs j)) 255 choose) (.action .reject)) f=
      (ord.bind fun n => relativeAge n tag).bind (fun v => eval (next v) f) := by
  intro choose
  rw [branch]
  change (if state.get f _ then _ else _)=_
  cases has : state.get f (StoreFrame.ordinalPresent bs cs)
  · simp only [has,Bool.false_eq_true,if_false] at ordinal;rw [←ordinal];rfl
  · simp only [has,if_true] at ordinal
    have bounded := bounds _ ordinal.symm
    rw [if_pos rfl,word,if_pos (by omega),←ordinal]
    simp only [Option.bind_some,relativeAge,choose]
    split <;> try rfl
    split <;> split <;> rfl

/-- Select the exact source age on the live machine, including complete
register words and ordinal arithmetic. A continuation rejects any index
too large to fit a slot. -/
theorem readAge_eq (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (start stop far : Nat)
    (next : Nat → Plan m) (f : Frame m) (st : State) (ord : Option Nat) (tag : UInt8)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (first : octet f (bytes start)=tag)
    (bounds : ∀ n,ord=some n → n<256)
    (ordinal : (if state.get f (StoreFrame.ordinalPresent bs cs) then some (number f fun j => state.pin (StoreFrame.ordinal bs cs j)) else none)=ord)
    (plain : tag.toNat≠248) (outside : ∀ age,cs-1<age → eval (next age) f=none)
    (medium : 240≤tag.toNat ∧ tag.toNat≤247 →
      start+2=stop ∧ octet f (bytes (start+1))=far.toUInt8)
    (escaped : tag.toNat=255 → eval (.uleb (fun j => bytes (start+1+j)) (stop-(start+1)) (cs-1)
      (fun v w => if start+1+w=stop then next v else .action .reject)) f=eval (next far) f) :
    eval (readAge state bytes start stop next) f=(selectedAge st.registers ord tag far).bind (fun v => eval (next v) f) := by
  let n := tag.toNat
  have byte_ : number f (bytes start)=n := congrArg UInt8.toNat first
  rw [readAge,word,byte_,if_pos (by have := tag.toNat_lt;omega)]
  unfold selectedAge
  by_cases small : n<64
  · rw [if_pos small,if_pos small];rfl
  · rw [if_neg small,if_neg small]
    by_cases pair : 240≤n ∧ n≤247
    · obtain ⟨end_,high⟩ := medium pair
      have value : number f (bytes (start+1))=far.toUInt8.toNat := congrArg UInt8.toNat high
      rw [if_pos pair,if_pos pair,if_pos end_,word,value,if_pos (by have := far.toUInt8.toNat_lt;omega)]
      rfl
    rw [if_neg pair,if_neg pair,if_neg plain]
    by_cases far_ : n=255
    · rw [if_pos far_,if_pos far_]
      exact escaped far_
    · rw [if_neg far_,if_neg far_]
      by_cases valid : 192≤n ∧ n<207
      · rw [dif_pos valid,dif_pos valid]
        let i : Fin 15 := ⟨n-192,by omega⟩
        let r := state.inside ((StoreFrame.store bs cs).register i)
        have value : valueOf r f=st.registers i := rep.reg i
        rw [word,value_length,value]
        by_cases eight : (st.registers i).length=8
        · rw [if_pos (by omega),if_pos eight,if_pos eight,Option.bind_some,word,wordPins_value r f (value ▸ eight),value]
          split
          · rfl
          · next large => exact (outside (VM.unsigned (st.registers i)) (Nat.lt_of_not_ge large)).symm
        · have reject : (if (st.registers i).length=8 then some (VM.unsigned (st.registers i)) else none)=none := if_neg eight
          rw [reject,Option.bind_none]
          split
          · rfl
          · rfl
      · rw [dif_neg valid,dif_neg valid]
        exact relative state n ord next f bounds ordinal

end RegScript.NanoBase.WalkBank
