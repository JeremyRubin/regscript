import RegScript.Nano.Bank.AgeSelect
import RegScript.Nano.Bank.Read
import RegScript.Nano.Bank.Operands
import RegScript.Nano.Bank.Selection

namespace RegScript.NanoBase.WalkBank
open CandidateProbe ControlBranch OperandFrame ReleaseMachine

theorem indexedPlan (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m)
    (pc w kind : Nat) (wire rest : Bytes) (age : Option (UInt8 × Nat)) (next : Nat → Plan m)
    (ord : Option Nat) (f : Frame m) (st : State) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (mode : kind/16=4 ∨ kind=160 ∨ kind=166) (enc : TapeBytes.AgeFields kind age wire rest)
    (width : w=(if kind<160 then 2 else 3)+wire.length-rest.length)
    (pin : ∀ j (in_ : j<wire.length),octet f (bytes (pc+(if kind<160 then 2 else 3)+j))=wire[j])
    (ordBound : ∀ n,ord=some n → n<256)
    (ordinal : (if state.get f (StoreFrame.ordinalPresent bs cs) then some (number f fun j => state.pin (StoreFrame.ordinal bs cs j)) else none)=ord)
    (done_ : ∀ n,cs-1<n → eval (next n) f=none) :
    eval (indexed state bytes pc w (kind<160) next) f=
      (age.bind (fun item => selectedAge st.registers ord item.1 item.2)).bind fun n => eval (next n) f := by
  rw [TapeBytes.AgeFields,if_pos mode] at enc
  obtain ⟨tag,payload,rfl,n,rfl,extra⟩ := enc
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
  apply readAge_eq state bytes head (pc+w) n next f st ord tag rep first ordBound ordinal done_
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

theorem peekPlan (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (id : Fin bs) (dst : Fin 15) (pc w kind : Nat) (wire rest : Bytes) (age : Option (UInt8 × Nat))
    (ord : Option Nat) (f : Frame m) (st : State) (v : Bank) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (has : st.banks[id.val]?=some v) (mode : kind/16=4 ∨ kind=160 ∨ kind=166) (enc : TapeBytes.AgeFields kind age wire rest)
    (width : w=(if kind<160 then 2 else 3)+wire.length-rest.length)
    (pin : ∀ j (in_ : j<wire.length),octet f (bytes (pc+(if kind<160 then 2 else 3)+j))=wire[j])
    (ordBound : ∀ n,ord=some n → n<256)
    (ordinal : (if state.get f (StoreFrame.ordinalPresent bs cs) then some (number f fun j => state.pin (StoreFrame.ordinal bs cs j)) else none)=ord) :
    let b := StoreFrame.bank id cs
    let r := state.inside ((StoreFrame.store bs cs).register dst)
    eval (use state bytes fee r 0 pc w (kind<160) id.val) f=
      (age.bind (fun item => selectedAge st.registers ord item.1 item.2)).bind fun n => eval (read state b r v.values.length n fee) f := by
  intro b r
  rw [use_installed state bytes fee r _ pc w _ id f st v rep has]
  apply indexedPlan state bytes pc w kind wire rest age _ ord f st rep mode enc width pin ordBound ordinal
  intro n bad
  rw [read,dif_neg (by omega)];rfl

end RegScript.NanoBase.WalkBank
