import RegScript.Nano.Signature.Write
import RegScript.ReleaseOrdinary
import RegScript.Nano.Transaction.TimelockOpcode

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch ReleaseMachine CandidateProbe TransactionFields

private def hostProvider (host : ReleaseMachine.Host) : CSource.Sighash.HostDigest :=
  fun site flag => (host.context.sighash site.toNat flag).bind fun v =>
    if h : v.length=32 then some ⟨v,h⟩ else none

/-- Normalize the actual imported SIGHASH reader, debit, digest lookup
and write. The code reader consumes exactly one flag before executing
the same cache and destination as the mounted frame. -/
theorem source_opcode (host : ReleaseMachine.Host) (ord : Option Nat) (pc dst : Nat) (st : State)
    (tx : RegScript.Host.Tx) (id : UInt32) (leaf : Bytes) (ann : Option Bytes)
    (raw : ∀ site flag,host.context.sighash site flag=RegScript.Host.sighash Hash.sha256 tx id leaf ann site flag) :
    ReleaseMachine.sigHash true host ord pc dst st=(do
      let operand::rest := st.code | none
      guard (25≤st.remaining)
      let flag ← VM.hashType {registers := st.registers} operand
      let cache := CSource.Sighash.select st.cache (VM.codePosition pc operand).toUInt32
      let (_,next) ← writeResult tx id leaf ann flag dst {st with code:=rest,remaining:=st.remaining-25,cache}
      return ((),next)) := by
  have hostEq : hostProvider host=provider tx id leaf ann := by funext s flag; simp [hostProvider,provider,raw]
  cases first : st.code with
  | nil => simp only [sigHash,CSource.ReleaseEffects.choose_eq,effects,codeByte,first,bind,StateT.bind,Option.bind_none]
  | cons operand rest =>
    let after := {st with code:=rest,remaining:=st.remaining-25}
    let cache := CSource.Sighash.select st.cache (VM.codePosition pc operand).toUInt32
    have read : codeByte st=some (operand,{st with code:=rest}) := by simp [codeByte,first]
    simp only [sigHash,CSource.ReleaseEffects.choose_eq,effects,if_true,bind,StateT.bind,read,
      Option.bind_some,CSource.Sighash.charge,CSource.Sighash.output]
    by_cases paid : 25≤st.remaining
    · simp only [debit,paid,if_true,Option.bind_some,guard]
      have load : (get : Op State) after=some (after,after) := rfl
      rw [load,Option.bind_some]
      change ((liftM (VM.hashType {registers := st.registers} operand) : Op UInt8) after).bind _ = _
      cases resolved : VM.hashType {registers := st.registers} operand with
      | none => rfl
      | some flag =>
        let selected := {after with cache}
        have hit : (liftM (some flag) : Op _) after=some (flag,after) := rfl
        rw [hit,Option.bind_some]
        have set : changeCache (fun c => CSource.Sighash.select c (VM.codePosition pc operand).toUInt32) after =
          some ((),selected) := rfl
        have get_ : getCache selected = some (cache,selected) := rfl
        rw [set,Option.bind_some,get_,Option.bind_some]
        have lift_eq (result : Option (CSource.Sighash.Digest × CSource.Sighash.Cache)) :
            (liftM result : Op _) selected=result.map (fun pair => (pair,selected)) := by cases result <;> rfl
        change ((liftM (CSource.Sighash.lookup (hostProvider host) cache flag) : Op _) selected).bind _=_
        rw [lift_eq,hostEq]
        simp only [Option.bind_some,writeResult,bind]
        cases found : CSource.Sighash.lookup (provider tx id leaf ann) cache flag with
        | none => rfl
        | some pair =>
          obtain ⟨d,c⟩ := pair
          change ReleaseMachine.write dst d.val {after with cache:=c} =
            ((ReleaseMachine.write dst d.val {after with cache:=c}).bind (fun x => some (c.view,x.2))).bind
              (fun x => some ((),x.2))
          cases ReleaseMachine.write dst d.val {after with cache:=c} with
          | none => rfl
          | some x => obtain ⟨u,s⟩ := x; cases u; rfl
    · simp only [debit,paid,if_false,Option.bind_none,guard]; rfl

open OperandFrame

theorem typePlan_eq (p : WalkPayload.Ports n m bs cs) (operand : UInt8) (next : UInt8 → Plan m)
    (f : Frame m) (st : State) (holds : StoreHolds (StoreFrame.store bs cs) (p.store.get f) st) :
    eval (typePlan p operand next) f =
      (VM.hashType {registers := st.registers} operand).bind (fun t => eval (next t) f) := by
  let src := operand &&& 0xbf
  by_cases h : 16 ≤ src.toNat ∧ src.toNat < 31
  · let reg : Fin 15 := ⟨src.toNat-16, by omega⟩
    let row := p.store.inside ((StoreFrame.store bs cs).register reg)
    have read : valueOf row f = st.registers reg := holds.reg reg
    unfold typePlan VM.hashType
    dsimp only [src] at h
    rw [dif_pos h,dif_pos h]
    change (if number f (rowSize row.pin) ≤ 1 then
      eval (if number f (rowSize row.pin) = 1 then
        .word (operandByte row 0) 255 (fun b => next b.toUInt8) else WalkValue.fail) f else none) = _
    dsimp only
    rw [value_length,read]
    cases data : st.registers reg with
    | nil => rfl
    | cons b bs =>
      cases bs with
      | nil =>
        have one := read.trans data
        have hd : octet f (operandByte row 0)=b := by
          rw [byte_value row f 0 (by simp [one]) (by decide)]
          simp [one]
        change (if (octet f (operandByte row 0)).toNat ≤ 255 then
          eval (next (octet f (operandByte row 0)).toNat.toUInt8) f else none) = eval (next b) f
        rw [hd,if_pos (by have := b.toNat_lt;omega),show b.toNat.toUInt8 = b from UInt8.ofNat_toNat]
      | cons => rfl
  · dsimp only [src] at h
    unfold typePlan VM.hashType
    rw [dif_neg h,dif_neg h]
    rfl

theorem signature_gate {s : Shape} {ann : Option Nat} (p : WalkPayload.Ports n m bs cs)
    (w : Layout width m) (raw : Layout (total s*8) m) (leaf : Fin 32 → BytePins m)
    (annex : Fin (ann.getD 0) → BytePins m) (short : 8≤bs) (next : UInt8 → Nat → Nat → Plan m)
    (h : UInt8) (pc : Nat) (f : Frame m) (high : h.toNat/16=13) :
    eval (plan p w raw leaf annex short next h pc 2) f =
      (run (p.fee 25) f).bind (fun g =>
        let operand := octet g (code p (pc+1))
        eval (typePlan p operand fun flag =>
          if valid : (VM.CCrypto.sighashSlot flag).toNat<7 then
            let cell : Fin 7 := ⟨_,valid⟩
            (.action (setPosition w (VM.codePosition pc operand)) : Plan m).seq
              ((fetch s ann raw leaf annex w flag cell).seq (emit p w short cell (h.toNat%16)))
          else WalkValue.fail) g) := by
  rw [signature_route _ _ _ _ _ _ _ _ _ _ high]
  change (run (p.fee 25) f).bind _ = _
  congr 1
  funext g
  let op := octet g (code p (pc+1))
  change (if op.toNat≤255 then _ else none) = _
  rw [if_pos (by have := op.toNat_lt;omega)]
  have cast : (bits (fun i => g (code p (pc+1) i))).toNat.toUInt8 = op := UInt8.ofNat_toNat
  dsimp only
  rw [cast]

end RegScript.NanoBase.WalkTransaction
