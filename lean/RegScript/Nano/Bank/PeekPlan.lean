import RegScript.Nano.Bank.AgeSelect
import RegScript.Nano.Bank.Read
import RegScript.Nano.Bank.Fields
import RegScript.Nano.Bank.Selection

namespace RegScript.NanoBase.WalkBank
open CandidateProbe ControlBranch OperandFrame ReleaseMachine

private theorem ordinary (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m)
    (pc w kind : Nat) (payload rest : Bytes) (tag : UInt8) (n : Nat) (next : Nat → Plan m)
    (ord : Option Nat) (f : Frame m) (st : State) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (notCursor : tag.toNat≠248)
    (extra : if 240≤tag.toNat ∧ tag.toNat≤247 then ∃ hi : UInt8, payload=hi::rest ∧ n=hi.toNat
      else if tag=255 then ReleaseBatch.u32 payload=some (n,rest) else n=0 ∧ payload=rest)
    (width : w=(if kind<160 then 2 else 3)+(tag::payload).length-rest.length)
    (pin : ∀ j (in_ : j<(tag::payload).length),octet f (bytes (pc+(if kind<160 then 2 else 3)+j))=(tag::payload)[j])
    (ordBound : ∀ n,ord=some n → n<256)
    (ordinal : (if state.get f (StoreFrame.ordinalPresent bs cs) then some (number f fun j => state.pin (StoreFrame.ordinal bs cs j)) else none)=ord)
    (done_ : ∀ n,cs-1<n → eval (next n) f=none) :
    eval (indexed state bytes pc w (kind<160) next) f=
      (selectedAge st.registers ord tag n).bind fun v => eval (next v) f := by
  let head := pc+(if kind<160 then 2 else 3)
  have tail : rest.length≤payload.length := by
    split at extra
    · obtain ⟨_,rfl,_⟩ := extra; simp
    by_cases extended : tag=255
    · rw [if_pos extended] at extra;exact (ReleaseBatch.u32_suffix extra).length_le
    · rw [if_neg extended] at extra;rw [extra.2];exact Nat.le_refl _
  have span : head+1+(payload.length-rest.length)=pc+w := by
    dsimp only [head];simp only [List.length_cons] at width;omega
  have positive : head<pc+w := by omega
  have head_ : (if decide (kind<160) then pc+2 else pc+3)=head := by by_cases h : kind<160 <;> simp [head,h]
  rw [indexed,head_,if_neg (by omega)]
  have first : octet f (bytes head)=tag := by
    have got := pin 0 (by simp)
    rw [Nat.add_zero] at got
    exact got.trans rfl
  apply readAge_eq state bytes head (pc+w) n next f st ord tag rep first ordBound ordinal notCursor done_
  · intro medium
    rw [if_pos medium] at extra
    obtain ⟨hi,rfl,rfl⟩ := extra
    constructor
    · simp only [List.length_cons] at span; omega
    · exact (pin 1 (by simp)).trans (by simp [List.getElem_cons_succ])
  intro far
  have extended : tag=255 := UInt8.toNat_inj.mp far
  rw [if_neg (by omega),if_pos extended] at extra
  let pins := fun j => bytes (head+1+j)
  let avail := pc+w-(head+1)
  have extent : avail=payload.length-rest.length := by dsimp only [avail];omega
  have input (j : Nat) (exists_ : j<avail) : octet f (pins j)=payload[j]'(by omega) := by
    have got := pin (j+1) (by simp;omega)
    simpa only [List.getElem_cons_succ,head,pins,show pc+(if kind<160 then 2 else 3)+1+j=pc+(if kind<160 then 2 else 3)+(j+1) by omega] using got
  rw [extendedAge pins payload rest n (cs-1) avail _ f extra extent input]
  by_cases limit : n≤cs-1
  · rw [if_pos limit,if_pos (by omega)]
  · rw [if_neg limit,done_ n (by omega)]

private theorem argBound {wire rest : Bytes} {arg : Nat} (ok : ReleaseBatch.u32 wire=some (arg,rest)) : arg≤2^32-1 := by
  rw [ReleaseBatch.u32] at ok
  cases got : ReleaseBatch.readDigits 5 wire with
  | none => simp [got] at ok
  | some pair =>
    obtain ⟨n,tail⟩ := pair
    simp only [got,Option.filter_some] at ok
    split at ok
    · cases ok; simp_all;omega
    · contradiction

theorem indexedPlan (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m)
    (pc w kind : Nat) (wire rest : Bytes) (age : Option ReleaseControl.BankAge) (next : Nat → Plan m)
    (ord : Option Nat) (f : Frame m) (st : State) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (ages : StoreFrame.Ages bs cs (state.get f) st.ages)
    (mode : kind/16=4 ∨ kind=160 ∨ kind=166) (enc : TapeBytes.AgeFields st.ages.length kind age wire rest)
    (width : w=(if kind<160 then 2 else 3)+wire.length-rest.length)
    (pin : ∀ j (in_ : j<wire.length),octet f (bytes (pc+(if kind<160 then 2 else 3)+j))=wire[j])
    (ordBound : ∀ n,ord=some n → n<256)
    (ordinal : (if state.get f (StoreFrame.ordinalPresent bs cs) then some (number f fun j => state.pin (StoreFrame.ordinal bs cs j)) else none)=ord)
    (done_ : ∀ n,cs-1<n → eval (next n) f=none) :
    eval (indexed state bytes pc w (kind<160) next) f=
      (resolution st ord age).bind fun (n,_) => eval (next n) (afterAge state age n f) := by
  unfold TapeBytes.AgeFields at enc
  rw [if_pos mode] at enc
  cases age with
  | none => contradiction
  | some item =>
    cases item with
    | indexed tag n =>
      obtain ⟨plain,payload,rfl,extra⟩ := enc
      rw [ordinary state bytes pc w kind payload rest tag n next ord f st rep plain extra width pin ordBound ordinal done_]
      simp only [resolution,Option.bind_some,resolveAge,sourceAge,afterAge]
      cases selectedAge st.registers ord tag n <;> rfl
    | cursor selector arg =>
      obtain ⟨bound,head,tail,rfl,first,second⟩ := enc
      have le := (ReleaseBatch.u32_suffix first).length_le
      have le' := (ReleaseBatch.u32_suffix second).length_le
      have fit : selector≤510 := by have := ages.room;omega
      let start := pc+(if kind<160 then 2 else 3)
      let firstWidth := head.length-tail.length
      let mid := start+1+firstWidth
      have span : start+1+(head.length-rest.length)=pc+w := by
        dsimp only [start];simp only [List.length_cons] at width;omega
      have midEq : mid+(tail.length-rest.length)=pc+w := by unfold mid firstWidth;omega
      have head_ : (if decide (kind<160) then pc+2 else pc+3)=start := by
        by_cases h : kind<160 <;> simp [start,h]
      have tag : number f (bytes start)=248 := congrArg UInt8.toNat (pin 0 (by simp))
      have input (j : Nat) (hj : j<head.length) : octet f (bytes (start+1+j))=head[j] := by
        have got := pin (j+1) (by simp;omega)
        simpa only [start,List.getElem_cons_succ,show pc+(if kind<160 then 2 else 3)+1+j=pc+(if kind<160 then 2 else 3)+(j+1) by omega] using got
      have suffix : head.drop firstWidth=tail := by
        unfold firstWidth
        obtain ⟨before,eq⟩ := ReleaseBatch.u32_suffix first
        rw [←eq];simp
      have input2 (j : Nat) (hj : j<tail.length) : octet f (bytes (mid+j))=tail[j] := by
        have small : firstWidth+j<head.length := by unfold firstWidth;omega
        unfold mid;rw [Nat.add_assoc,input _ small]
        have eq := congrArg (fun l => l[j]?) suffix
        simpa [List.getElem?_drop,small,hj] using eq
      rw [indexed,head_,if_neg (by omega),readAge]
      change (if number f (bytes start)≤255 then _ else _) = _
      have raw : (bits (fun i => f (bytes start i))).toNat=248 := tag
      rw [if_pos (by omega),raw]
      simp only [show ¬248<64 by decide,show ¬(240≤248 ∧ 248≤247) by decide,if_false,if_true]
      rw [TapeField.select _ head tail selector _ _ _ f first fit (by omega) (by omega)
        (fun i hi => input i (by omega))]
      rw [TapeField.select _ tail rest arg _ _ _ f second (argBound second)
        (by unfold mid firstWidth at midEq;omega) (by unfold mid firstWidth at midEq;omega)
        (fun i hi => input2 i (by unfold mid firstWidth at midEq;omega))]
      rw [if_pos midEq,cursor_eq state selector arg next f st ages bound]
      rfl

theorem peekPlan (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (id : Fin bs) (dst : Fin 15) (pc w kind : Nat) (wire rest : Bytes) (age : Option ReleaseControl.BankAge)
    (ord : Option Nat) (f : Frame m) (st : State) (v : Bank) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (ages : StoreFrame.Ages bs cs (state.get f) st.ages)
    (has : st.banks[id.val]?=some v) (mode : kind/16=4 ∨ kind=160 ∨ kind=166) (enc : TapeBytes.AgeFields st.ages.length kind age wire rest)
    (width : w=(if kind<160 then 2 else 3)+wire.length-rest.length)
    (pin : ∀ j (in_ : j<wire.length),octet f (bytes (pc+(if kind<160 then 2 else 3)+j))=wire[j])
    (ordBound : ∀ n,ord=some n → n<256)
    (ordinal : (if state.get f (StoreFrame.ordinalPresent bs cs) then some (number f fun j => state.pin (StoreFrame.ordinal bs cs j)) else none)=ord) :
    let b := StoreFrame.bank id cs
    let r := state.inside ((StoreFrame.store bs cs).register dst)
    eval (use state bytes fee r 0 pc w (kind<160) id.val) f=
      (resolution st ord age).bind fun (n,_) => eval (read state b r v.values.length n fee) (afterAge state age n f) := by
  intro b r
  rw [use_installed state bytes fee r _ pc w _ id f st v rep has]
  apply indexedPlan state bytes pc w kind wire rest age _ ord f st rep ages mode enc width pin ordBound ordinal
  intro n bad
  rw [read,dif_neg (by omega)];rfl

end RegScript.NanoBase.WalkBank
