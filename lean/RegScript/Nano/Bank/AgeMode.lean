import RegScript.Nano.Bank.AgeWord
import RegScript.Nano.Control.TapeField

namespace RegScript.NanoBase.WalkBank
open OperandFrame ReleaseMachine CandidateProbe ControlBranch

def relativeAge (ord : Nat) (tag : Nat) : Option Nat :=
  if tag<128 then some (tag-64+ord)
  else if tag<192 then if ord≤tag-128 then some (tag-128-ord) else none
  else if 208≤tag ∧ tag<240 then some (tag-208+2*ord) else none

def selectedAge (regs : Fin 15 → Bytes) (ord : Option Nat) (tag : UInt8) (far : Nat) : Option Nat :=
  let n := tag.toNat
  if n<64 then some n
  else if 240≤n ∧ n≤247 then some (64+(n-240)+8*far.toUInt8.toNat)
  else if n=255 then some far
  else if valid : 192≤n ∧ n<207 then
    let v := regs ⟨n-192,by omega⟩
    if v.length=8 then some (VM.unsigned v.reverse) else none
  else ord.bind fun i => relativeAge i n

private theorem liftState (x : Option α) (st : State) :
    (liftM x : Op α) st=x.map (fun v => (v,st)) := by cases x <;> rfl
private theorem condition (p : Prop) [Decidable p] (st : State) :
    (guard p : Op Unit) st=if p then some ((),st) else none := by by_cases ok : p <;> simp [guard,ok] <;> rfl

theorem sourceAge (st : State) (ord : Option Nat) (tag : UInt8) (far : Nat) :
    bankAge ord tag far st=(selectedAge st.registers ord tag far).map (fun v => (v,st)) := by
  let n := tag.toNat
  simp only [bankAge,selectedAge,show tag.toNat=n from rfl]
  by_cases small : n<64
  · simp only [if_pos small];rfl
  rw [if_neg small,if_neg small]
  by_cases medium : 240≤n ∧ n≤247
  · simp only [if_pos medium]; rfl
  rw [if_neg medium,if_neg medium]
  by_cases escaped : n=255
  · simp only [if_pos escaped];rfl
  rw [if_neg escaped,if_neg escaped]
  by_cases inReg : 192≤n ∧ n<207
  · rw [if_pos inReg,dif_pos inReg]
    let r : Fin 15 := ⟨n-192,by omega⟩
    have idx : (n-192).toUInt8.toNat=n-192 := UInt8.toNat_ofNat_of_lt' (by change n-192<256;omega)
    have val : ReleaseMachine.source ord (n-192).toUInt8 st=some (st.registers r,st) := by
      simp only [ReleaseMachine.source,idx,dif_pos (show n-192<15 by omega)];rfl
    simp only [bind,StateT.bind,val,Option.bind_some,condition]
    by_cases eight : (st.registers r).length=8
    · rw [if_pos eight,if_pos eight];rfl
    · rw [if_neg eight,if_neg eight];rfl
  · rw [if_neg inReg,dif_neg inReg]
    simp only [bind,StateT.bind,liftState]
    cases ord with
    | none => rfl
    | some o =>
      simp only [Option.map_some,Option.bind_some,relativeAge]
      by_cases a : n<128
      · simp only [if_pos a];rfl
      rw [if_neg a,if_neg a]
      by_cases b : n<192
      · rw [if_pos b,if_pos b,StateT.bind,condition]
        by_cases c : o≤n-128 <;> simp only [c,↓reduceIte] <;> rfl
      · rw [if_neg b,if_neg b,StateT.bind,condition]
        by_cases d : 208≤n ∧ n<240 <;> simp only [d,↓reduceIte] <;> rfl

def resolution (st : State) (ord : Option Nat) (age : Option ReleaseControl.BankAge) :=
  age.bind fun item => resolveAge ord item st

def afterAge (state : Layout (StoreFrame.size bs cs) m) (age : Option ReleaseControl.BankAge) (n : Nat)
    (f : Frame m) := match age with
  | some (.cursor selector _) => moved state selector n f
  | _ => f

theorem resolved {st t : State} {ord : Option Nat} {age : Option ReleaseControl.BankAge} {n : Nat}
    (done : resolution st ord age=some (n,t)) : ∃ ages, t={st with ages} := by
  cases age with
  | none => contradiction
  | some item =>
    cases item with
    | indexed b ext =>
      change bankAge ord b ext st=some (n,t) at done
      rw [sourceAge] at done
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp done
      cases eq; exact ⟨_,rfl⟩
    | cursor selector arg =>
      change moveCursor selector arg st=some (n,t) at done
      exact ⟨_,(move_result done).2⟩

private theorem boundedNarrow (xs : Bytes) (x w cap : Nat) (wide : UlebSelect.bounded xs x=some (x,w)) :
    UlebSelect.bounded xs cap=(if x≤cap then some (x,w) else none) := by
  cases parsed : ReleaseBatch.u32 xs with
  | none => simp [UlebSelect.bounded,parsed] at wide
  | some p =>
    obtain ⟨v,rest⟩ := p
    simp [UlebSelect.bounded,parsed,guard] at wide
    split at wide
    · simp at wide; obtain ⟨rfl,rfl⟩ := wide
      by_cases fits : v≤cap <;> simp [UlebSelect.bounded,parsed,guard,fits]
    · contradiction

theorem extendedAge (pins : UlebSelect.BytePins m) (wire rest : Bytes) (v cap avail : Nat) (after_ : Nat → Nat → Plan m)
    (f : Frame m) (hit : ReleaseBatch.u32 wire=some (v,rest)) (extent : avail=wire.length-rest.length)
    (bytes : ∀ j (h : j<avail),octet f (pins j)=wire[j]'(by omega)) :
    eval (.uleb pins avail cap after_) f=if v≤cap then eval (after_ v avail) f else none := by
  have known := TapeField.bounded wire rest v v avail hit (by omega) (by omega)
  have read : (List.ofFn fun i : Fin (min avail 5) => octet f (pins i.val))=wire.take (min avail 5) := by
    apply List.ext_getElem (by simp;omega)
    intro j one _
    simp only [List.getElem_ofFn,List.getElem_take]
    exact bytes j (by simp at one;omega)
  change (UlebSelect.bounded (List.ofFn _) cap).bind _=_
  rw [read,boundedNarrow _ _ _ _ known,←extent]
  split <;> rfl

end RegScript.NanoBase.WalkBank
