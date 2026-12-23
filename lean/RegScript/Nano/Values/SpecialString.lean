import RegScript.Nano.Segments.LiteralSource

namespace RegScript.NanoBase.WalkPayload
open ReleaseMachine

theorem tagValue (id : UInt8) (valid : id.toNat≤2) :
    ∃ v, specialStrings[id.toNat]? = some v ∧ v.length = 32 := by
  have fit : id.toNat<specialStrings.length := by simp [specialStrings];omega
  refine ⟨_,List.getElem?_eq_getElem fit,?_⟩
  simp only [specialStrings,List.getElem_map,Hash.sha256_length]

theorem specialSource (host : Host) (os : List Nat) (off : Nat) (h id : UInt8) (st : State)
    (group : h.toNat/16=2) (valid : id.toNat≤2) (v : Bytes) (value : specialStrings[id.toNat]? = some v) :
    ordinary host os off h [255,id] st =
      (WalkMeter.chargeState {st with code:=[]} 4 0).bind fun paid =>
        (ReleaseMachine.write (h.toNat%16) v paid).map Prod.snd := by
  have fam : (family h).val=2 := group
  have small : id < 253 := by change id.toNat < 253;omega
  have read : VM.readCompact [id] = some (id.toNat,[]) := by simp [VM.readCompact,small]
  have narrow : id.toNat.toUInt64.toNat=id.toNat := by
    change id.toNat % 2^64=id.toNat
    omega
  simp only [ordinary,execute,fam,if_neg (by decide : ¬2=11),if_true,framed,StateT.run,ReleaseMachine.constant,
    List.head?_cons,specialString,CSource.ReleaseEffects.choose_eq,effects,CSource.ReleaseEffects.compactCode_eq,
    codeByte,compactCode,bind,StateT.bind,pure,Option.bind_some,read,narrow,value]
  have loaded : (liftM (some v) : Op Bytes) = pure v := rfl
  by_cases enough : 4≤st.remaining
  all_goals simp only [loaded,StateT.pure,debit,WalkMeter.chargeState,WalkMeter.paid,
    enough,↓reduceIte,Option.bind_some,Option.bind_none,guard,pure,failure,frameResult,List.isEmpty_nil,Nat.add_zero]
  all_goals first | rfl | exact bind_pure_comp (m:=Option) Prod.snd _

end RegScript.NanoBase.WalkPayload
