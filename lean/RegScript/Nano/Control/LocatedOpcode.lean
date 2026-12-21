import RegScript.Nano.Storage.SavedValue
import RegScript.Nano.Transaction.ExplicitOpcode

namespace RegScript.NanoBase.WalkTransaction
open VM ReleaseMachine ControlBranch CandidateProbe OperandFrame TransactionFields

def locatedArgs (dst : Option (Fin 15)) : Bytes :=
  match dst with | none => [0x1b,0xff] | some i => [0x1b,0xfe,i.val.toUInt8]

def locatedTail (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (dst : Option (Fin 15)) :=
  ((Plan.action (permittedSite w)).seq ((match dst with
    | none => Plan.action .skip
    | some i => storeSite p w short i.val).seq (.action (change w))))

private theorem byteStep (p : BytePins m) (next : Nat → Plan m) (f : Frame m) :
    eval (.word p 255 next) f=eval (next (octet f p).toNat) f := by
  have b := (octet f p).toNat_lt
  change (if (octet f p).toNat≤255 then _ else none)=_
  rw [if_pos (by omega)];rfl

/-- Select HERE or SAVE from the actual physical instruction bytes,
including the checked destination register carried only by SAVE. -/
theorem located_gate {s : Shape} {ann : Option Nat} (p : WalkPayload.Ports n m bs cs) (w : Layout width m)
    (raw : Layout (total s*8) m) (leaf : Fin 32 → BytePins m) (a : Fin (ann.getD 0) → BytePins m)
    (short : 8≤bs) (mainSize : Fin 32 → Fin m) (here : Nat → Layout 32 m → Plan m)
    (fallback : UInt8 → Nat → Nat → Plan m) (h : UInt8) (pc : Nat) (target : Option (Fin 15))
    (f : Frame m) (family : h.toNat/16=11) (cmd : octet f (code p (pc+1))=0x1b)
    (sel : octet f (code p (pc+2))=(if target.isSome then 0xfe else 0xff))
    (dst : ∀ i,target=some i → octet f (code p (pc+3))=i.val.toUInt8) (amount : Nat)
    (length : number f mainSize=amount) (cap : amount≤4000000) :
    eval (plan p w raw leaf a short mainSize here fallback h pc (1+(locatedArgs target).length)) f=
      (run (p.fee (units amount)) f).bind fun t => (eval (here pc (nextSite w)) t).bind (eval (locatedTail p w short target)) := by
  rw [plan,if_neg (by omega),if_pos family,byteStep,cmd]
  cases target with
  | none =>
    change eval (.word (code p (pc+2)) 255 _) f=_
    rw [byteStep,sel]
    change eval (.word mainSize 4000000 _) f=_
    change (if number f mainSize≤4000000 then eval _ f else none)=_
    have word : (bits fun i => f (mainSize i)).toNat=amount := length
    rw [length,if_pos cap,word];rfl
  | some i =>
    change eval (.word (code p (pc+2)) 255 _) f=_
    rw [byteStep,sel]
    change (if (octet f (code p (pc+3))).toNat≤14 then _ else none)=_
    have fit : i.val<256 := by have := i.isLt;omega
    have byte : i.val.toUInt8.toNat=i.val := Nat.mod_eq_of_lt fit
    rw [dst i rfl,byte,if_pos (by have := i.isLt;omega)]
    change eval (.word mainSize 4000000 _) f=_
    change (if number f mainSize≤4000000 then eval _ f else none)=_
    have word : (bits fun j => f (mainSize j)).toNat=amount := length
    rw [length,if_pos cap,word]
    have reg : (bits fun j => f (code p (pc+3) j)).toNat=i.val := (congrArg UInt8.toNat (dst i rfl)).trans byte
    rw [reg];rfl

def locatedState (target : Option (Fin 15)) (v : Nat) (st : State) : State :=
  let q := match target with
    | none => st
    | some i => {st with registers:=fun r => if r.val=i.val then bigEndian v 4 else st.registers r}
  {q with cache:=CSource.Sighash.select st.cache v.toUInt32}

private theorem failed (s : State) : (failure : Op Unit) s=none := rfl

private theorem lifted (x : Option Nat) (s : State) : (liftM x : Op Nat) s=x.map (fun v => (v,s)) := by
  cases x <;> rfl

set_option linter.unusedSimpArgs false in
/-- This is the complete release transition, including the reserved
site sentinel, main-byte debit, saved register and cache invalidation. -/
theorem located_source (host : ReleaseMachine.Host) (ords : List Nat) (pc dst : Nat) (st : State)
    (target : Option (Fin 15)) (rest : Bytes) (head_ : st.code=locatedArgs target++rest) :
    sourcePolicy host ords pc dst st =
      if units host.mainSize≤st.remaining then
        (host.siteAt ords pc).bind fun v => if v<0xffffffff then
          some ((),locatedState target v {st with code:=rest,remaining:=st.remaining-units host.mainSize}) else none
      else none := by
  rw [sourcePolicy_eq]
  cases target with
  | none =>
    simp only [locatedArgs,List.cons_append,List.nil_append] at head_
    simp only [ReleaseMachine.policy,codeByte,head_,bind,StateT.bind,pure,Option.bind_some,if_true]
    simp only [selectSite,← CSource.Sighash.select_eq,effects,codeByte,bind,StateT.bind,pure,Option.bind_some]
    by_cases budget : units host.mainSize≤st.remaining
    · rw [if_pos budget]
      cases result : host.siteAt ords pc with
      | none => simp [bind,pure,StateT.bind,StateT.pure,lifted,failed,codeByte,debit,budget,guard,result]
      | some v => by_cases valid : v<0xffffffff <;> simp [bind,pure,StateT.bind,StateT.pure,lifted,failed,codeByte,debit,budget,guard,result,valid,locatedState,changeCache] <;> rfl
    · simp [bind,pure,StateT.bind,StateT.pure,lifted,failed,codeByte,debit,budget]
  | some i =>
    simp only [locatedArgs,List.cons_append,List.nil_append] at head_
    have fit : i.val<256 := by have := i.isLt;omega
    have byte : i.val.toUInt8.toNat=i.val := Nat.mod_eq_of_lt fit
    have room : i.val.toUInt8<15 := by change i.val.toUInt8.toNat<15;rw [byte];exact i.isLt
    have different : i.val≠15 := by have := i.isLt;omega
    simp only [ReleaseMachine.policy,codeByte,head_,bind,StateT.bind,pure,Option.bind_some,if_true]
    simp only [selectSite,← CSource.Sighash.select_eq,effects,codeByte,bind,StateT.bind,pure,Option.bind_some]
    by_cases budget : units host.mainSize≤st.remaining
    · rw [if_pos budget]
      cases result : host.siteAt ords pc with
      | none => simp [bind,pure,StateT.bind,StateT.pure,lifted,failed,codeByte,debit,budget,guard,room,result]
      | some v => by_cases valid : v<0xffffffff <;>
          simp [bind,pure,StateT.bind,StateT.pure,lifted,failed,codeByte,debit,budget,guard,room,result,valid,locatedState,ReleaseMachine.write,byte,different,i.isLt,changeCache] <;> rfl
    · simp [bind,pure,StateT.bind,StateT.pure,lifted,failed,codeByte,debit,budget,guard,room]

end RegScript.NanoBase.WalkTransaction
