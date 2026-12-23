import RegScript.Nano.Segments.LiteralSource

namespace RegScript.NanoBase.WalkPayload
open ReleaseMachine

theorem specialValue (id : UInt8) (valid : id.toNat≤ReleaseConstantFields.lastID) :
    ∃ v, specialStrings[id.toNat]? = some v ∧ v.length = 32 := by
  have fit : id.toNat<specialStrings.length := by rw [specialStrings_length]; omega
  refine ⟨_,List.getElem?_eq_getElem fit,?_⟩
  have mem := List.getElem_mem fit
  simp only [specialStrings,List.mem_append,List.mem_map,List.mem_singleton] at mem ⊢
  rcases mem with ⟨_,_,tag⟩ | raw
  · rw [← tag,Hash.sha256_length]
  · rw [raw]; rfl

theorem specialSource (host : Host) (os : List Nat) (off : Nat) (h id : UInt8) (st : State)
    (group : h.toNat/16=2) (valid : id.toNat≤ReleaseConstantFields.lastID)
    (v : Bytes) (value : specialStrings[id.toNat]? = some v) :
    ordinary host os off h [255,id] st =
      (WalkMeter.chargeState {st with code:=[]} 4 0).bind fun paid =>
        (ReleaseMachine.write (h.toNat%16) v paid).map Prod.snd := by
  have fam : (family h).val=2 := group
  have small : id < 253 := Nat.lt_of_le_of_lt valid ReleaseConstantFields.lastID_small
  have read : VM.readCompact [id] = some (id.toNat,[]) := by simp [VM.readCompact,small]
  have narrow : id.toNat.toUInt64.toNat=id.toNat := by
    change id.toNat % 2^64=id.toNat
    exact Nat.mod_eq_of_lt (Nat.lt_trans id.toNat_lt (by decide))
  simp only [ordinary,execute,fam,if_neg (by decide : ¬2=11),if_true,framed,StateT.run,ReleaseMachine.constant,
    List.head?_cons,specialString,CSource.ReleaseEffects.choose_eq,effects,CSource.ReleaseEffects.compactCode_eq,
    codeByte,compactCode,bind,StateT.bind,pure,Option.bind_some,read,narrow,value]
  have loaded : (liftM (some v) : Op Bytes) = pure v := rfl
  by_cases enough : 4≤st.remaining
  all_goals simp only [loaded,StateT.pure,debit,WalkMeter.chargeState,WalkMeter.paid,
    enough,↓reduceIte,Option.bind_some,Option.bind_none,guard,pure,failure,frameResult,List.isEmpty_nil,Nat.add_zero]
  all_goals first | rfl | exact bind_pure_comp (m:=Option) Prod.snd _

end RegScript.NanoBase.WalkPayload
