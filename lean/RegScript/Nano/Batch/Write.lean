import RegScript.Nano.Batch.Load

namespace RegScript.NanoBase.WalkBatch
open ReleaseBatch ControlBranch

private theorem argBound {wire rest : Bytes} {v : Nat} (ok : u32 wire=some (v,rest)) : v≤2^32-1 := by
  rw [u32] at ok
  cases got : readDigits 5 wire with
  | none => simp [got] at ok
  | some pair =>
    obtain ⟨n,tail⟩ := pair
    simp only [got,Option.filter_some] at ok
    split at ok
    · cases ok; simp_all;omega
    · contradiction

variable {p : Ports n m bs cs} {fee : Fee m} {call : Invoke m} {e : Effects σ}
  {rel : Frame m → σ → Prop} {d : ReleaseControl.Directory} {code : Bytes}

theorem Runtime.argument (model : Runtime p fee call e rel d code) (f : Frame m) (st : σ)
    (held : rel f st) (dst : Fin 15) (off endPos : Nat) (wire rest : Bytes) (a : Arg)
    (seg : Section code off wire) (parsed : readArg d.cursorBanks.length wire=some (a,rest))
    (room : off+(wire.length-rest.length)≤endPos) (limit : endPos≤off+wire.length)
    (next : Nat → Plan m) (resume : σ → Option σ)
    (step : ∀ g t,rel g t → Option.Rel rel (eval (next (off+(wire.length-rest.length))) g) (resume t)) :
    Option.Rel rel (eval (WalkBatch.argument p fee dst off endPos next) f)
      ((load e d.cursorBanks dst.val st a).bind resume) := by
  simp only [readArg,bind,Option.bind_eq_some_iff,Prod.exists] at parsed
  obtain ⟨sel,xs,hs,v,t,hv,parsed⟩ := parsed
  have lx := (u32_suffix hs).length_le
  have lt' := (u32_suffix hv).length_le
  have cap := model.valid.cursors
  have range : sel≤2*d.cursorBanks.length ∧ rest.length≤t.length := by
    split at parsed <;> simp only [Option.bind_eq_some_iff,Prod.exists] at parsed
    · obtain ⟨_,_,value,_,taken,_,rfl⟩ := parsed
      change (if v≤t.length then some (t.take v,t.drop v) else none) = some (value,rest) at taken
      split at taken <;> cases taken
      simp;omega
    · obtain ⟨_,guarded,_,rfl⟩ := parsed
      simp [guard,failure] at guarded
      exact ⟨guarded,by omega⟩
  have source := model.encoded f st held
  rw [WalkBatch.argument,Section.field p f seg source hs 510 endPos (by omega) (by omega) limit,
    Section.field p f (seg.suffix (u32_suffix hs)) source hv (2^32-1) endPos (argBound hv)
      (by omega) (by omega)]
  have after := seg.suffix ((u32_suffix hv).trans (u32_suffix hs))
  rw [show off+(wire.length-xs.length)+(xs.length-t.length)=off+(wire.length-t.length) by omega]
  split at parsed <;> simp only [Option.bind_eq_some_iff,Prod.exists] at parsed
  · rename_i zero
    obtain ⟨_,guarded,value,_,taken,rfl,rfl⟩ := parsed
    change (if v≤t.length then some (t.take v,t.drop v) else none) = some (value,rest) at taken
    split at taken <;> cases taken
    rename_i fits
    simp [guard,failure] at guarded
    have small : v≤520 := guarded
    simp only [List.length_drop] at room step
    rw [if_pos zero,if_pos (by omega),eval]
    apply LoopOrdinal.bind (model.literal f st held dst _ _ t after small fits)
    rw [show off+(wire.length-t.length)+v=off+(wire.length-(t.length-v)) by omega]
    exact step
  · rename_i nonzero
    obtain ⟨_,_,rfl,rfl⟩ := parsed
    rw [if_neg nonzero,eval]
    exact LoopOrdinal.bind (model.bank f st held dst sel v (by omega)) step

theorem Runtime.arguments (model : Runtime p fee call e rel d code) (f : Frame m) (st : σ)
    (held : rel f st) (dest count off endPos : Nat) (wire rest : Bytes) (args : List Arg)
    (seg : Section code off wire) (parsed : readArgs d.cursorBanks.length count wire=some (args,rest))
    (fits : dest+count≤15) (room : off+(wire.length-rest.length)≤endPos) (limit : endPos≤off+wire.length)
    (next : Nat → Plan m) (resume : σ → Option σ)
    (step : ∀ g t,rel g t → Option.Rel rel (eval (next (off+(wire.length-rest.length))) g) (resume t)) :
    Option.Rel rel (eval (WalkBatch.arguments p fee endPos next count dest off) f)
      ((loadArgs e d.cursorBanks args dest st).bind resume) := by
  induction count generalizing dest off wire args f st with
  | zero =>
    cases parsed
    simp only [Nat.sub_self,Nat.add_zero] at step
    exact step f st held
  | succ count ih =>
    simp only [readArgs,bind,Option.bind_eq_some_iff,Prod.exists] at parsed
    obtain ⟨a,xs,one,tail,_,more,rfl,rfl⟩ := parsed
    have lx := (arg_suffix _ _ _ _ one).length_le
    have lr := (args_suffix _ _ _ _ _ more).length_le
    rw [WalkBatch.arguments,dif_pos (by omega),loadArgs]
    simp only [bind,Option.bind_assoc]
    apply model.argument _ _ held _ off endPos wire xs a seg one (by omega) limit
    intro g t hold
    apply ih g t hold _ _ xs tail (seg.suffix (arg_suffix _ _ _ _ one)) more
      (by omega) (by omega) (by omega)
    rw [show off+(wire.length-xs.length)+(xs.length-rest.length)=off+(wire.length-rest.length) by omega]
    exact step

end RegScript.NanoBase.WalkBatch
