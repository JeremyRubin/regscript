import RegScript.Nano.Signature.Write
import RegScript.ReleaseOrdinary

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch ReleaseMachine CandidateProbe TransactionFields

private def hostProvider (host : ReleaseMachine.Host) : CSource.Sighash.HostDigest :=
  fun site flag => (host.context.sighash site.toNat flag).bind fun v =>
    if h : v.length=32 then some ⟨v,h⟩ else none

/-- Normalize the actual imported SIGHASH reader, debit, digest lookup
and write. The code reader consumes exactly one flag before executing
the same cache and destination as the mounted frame. -/
theorem source_opcode (host : ReleaseMachine.Host) (ord : Option Nat) (dst : Nat) (st : State)
    (tx : RegScript.Host.Tx) (id : UInt32) (leaf : Bytes) (ann : Option Bytes)
    (raw : ∀ site flag,host.context.sighash site flag=RegScript.Host.sighash Hash.sha256 tx id leaf ann site flag) :
    ReleaseMachine.sigHash true host ord dst st=(do
      let flag::rest := st.code | none
      guard (25≤st.remaining)
      let (_,next) ← writeResult tx id leaf ann flag dst {st with code:=rest,remaining:=st.remaining-25}
      return ((),next)) := by
  have hostEq : hostProvider host=provider tx id leaf ann := by funext s flag; simp [hostProvider,provider,raw]
  cases first : st.code with
  | nil => simp only [sigHash,CSource.ReleaseEffects.choose_eq,effects,codeByte,first,bind,StateT.bind,Option.bind_none]
  | cons flag rest =>
    let after := {st with code:=rest,remaining:=st.remaining-25}
    have read : codeByte st=some (flag,{st with code:=rest}) := by simp [codeByte,first]
    simp only [sigHash,CSource.ReleaseEffects.choose_eq,effects,if_true,bind,StateT.bind,read,
      Option.bind_some,CSource.Sighash.charge,CSource.Sighash.output]
    by_cases paid : 25≤st.remaining
    · simp only [debit,paid,if_true,Option.bind_some,guard]
      have get : getCache after = some (st.cache,after) := rfl
      rw [get,Option.bind_some]
      have lift_eq (result : Option (CSource.Sighash.Digest × CSource.Sighash.Cache)) :
          (liftM result : Op _) after=result.map (fun pair => (pair,after)) := by cases result <;> rfl
      change ((liftM (CSource.Sighash.lookup (hostProvider host) st.cache flag) : Op _) after).bind _=_
      rw [lift_eq]
      rw [hostEq,writeResult]
      cases found : CSource.Sighash.lookup (provider tx id leaf ann) st.cache flag with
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

/-- The mounted opcode pays before reading its live flag. Every reserved
flag rejects and every recognized flag selects one of the seven slots. -/
theorem signature_gate {s : Shape} {ann : Option Nat} (p : WalkPayload.Ports n m bs cs)
    (w : Layout width m) (raw : Layout (total s*8) m) (leaf : Fin 32 → BytePins m)
    (annex : Fin (ann.getD 0) → BytePins m) (short : 8≤bs) (mainSize : Fin 32 → Fin m)
    (here : Nat → Layout 32 m → Plan m) (next : UInt8 → Nat → Nat → Plan m)
    (h : UInt8) (pc : Nat) (f : Frame m) (high : h.toNat/16=13) :
    eval (plan p w raw leaf annex short mainSize here next h pc 2) f =
      (run (p.fee 25) f).bind (fun g =>
        let flag := octet g (fun j => p.source.pin (p.code (pc+1) j))
        if valid : (VM.CCrypto.sighashSlot flag).toNat<7 then
          let cell := ⟨_,valid⟩
          eval ((fetch s ann raw leaf annex w flag cell).seq (emit p w short cell (h.toNat%16))) g
        else none) := by
  rw [plan,if_pos high]
  change (run (p.fee 25) f).bind _ = _
  congr 1
  funext g
  let flag := octet g (fun j => p.source.pin (p.code (pc+1) j))
  change (if flag.toNat≤255 then _ else none) = _
  have small : flag.toNat<256 := flag.toBitVec.isLt
  rw [if_pos (by change flag.toNat≤255; omega)]
  let continuation (b : UInt8) : Plan m :=
    if valid : (VM.CCrypto.sighashSlot b).toNat<7 then
      let cell := ⟨_,valid⟩
      (fetch s ann raw leaf annex w b cell).seq (emit p w short cell (h.toNat%16))
    else WalkValue.fail
  change eval (continuation flag.toNat.toUInt8) g=_
  rw [show flag.toNat.toUInt8=flag from UInt8.ofNat_toNat]
  dsimp only [continuation]
  by_cases valid : (VM.CCrypto.sighashSlot flag).toNat<7
  · rw [dif_pos valid,dif_pos valid]
  · rw [dif_neg valid,dif_neg valid]; rfl

end RegScript.NanoBase.WalkTransaction
