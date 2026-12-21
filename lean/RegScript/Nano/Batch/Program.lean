import RegScript.Nano.Batch.Execution

namespace RegScript.NanoBase.WalkBatch
open ReleaseBatch ControlBranch CandidateProbe

theorem Section.chunk {code wire : Bytes} {off : Nat} (h : Section code off wire) (at_ extent : Nat) (fits : at_≤wire.length) :
    Section code (off+at_) ((wire.drop at_).take extent) := by
  obtain ⟨head,tail,rfl,rfl⟩ := h
  refine ⟨head++wire.take at_,(wire.drop at_).drop extent++tail,by simp [Nat.min_eq_left fits],?_⟩
  simp only [List.append_assoc]
  rw [←List.append_assoc ((wire.drop at_).take extent),List.take_append_drop,←List.append_assoc (wire.take at_),List.take_append_drop]

private theorem countBound {wire : Bytes} {routines : Nat} {v : BatchFrame.Fields} (parse : BatchFrame.plan routines wire=some v) :
    1+v.sizeWidth+routines+v.countWidth+v.count+v.size≤wire.length ∧ v.count≤255 ∧ 0<wire.length := by
  unfold BatchFrame.plan at parse
  simp only [guard,pure,bind,Option.bind_eq_some_iff,Prod.exists] at parse
  obtain ⟨_,present,sz,sw,read,_,_,_,_,c,cw,field,_,enough,ok⟩ := parse
  cases ok
  have bound : c≤min wire.length 255 := by
    unfold UlebSelect.bounded at field
    simp [guard,Option.bind_eq_some_iff,Prod.exists] at field
    grind
  split at present <;> try contradiction
  split at enough <;> try contradiction
  exact ⟨by assumption,by change c≤255;omega,by assumption⟩

theorem Runtime.framedExecute (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop) (routines : Nat) (model : Runtime p fee call e rel routines)
    (banks free first : Nat) (b : Batch) (v : BatchFrame.Fields) (code wire : Bytes)
    (f : Frame m) (st : σ) (held : rel f st) (section_ : Section code first wire)
    (bound : first+wire.length<2^32) (encoded : ∀ g t,rel g t → UlebSelect.Encoded p.bytes (p.source.get g) code)
    (plan : BatchFrame.plan routines wire=some v) (decoded : (BatchFrame.unpack routines wire v).1.decode banks free=some b) :
    Option.Rel rel (eval (replay p fee call first routines v) f) (ReleaseBatch.execute e b st) := by
  let a := 1+v.sizeWidth
  let ids := a+routines+v.countWidth
  let start := ids+v.count
  let arities := (wire.drop a).take routines
  let names := (wire.drop ids).take v.count
  let data := (wire.drop start).take v.size
  have ⟨range,cap,live⟩ := countBound plan
  have arityLen : arities.length=routines := by simp [arities,a];omega
  have namesLen : names.length=v.count := by simp [names,ids,a];omega
  have dataLen : data.length=v.size := by simp [data,start,ids,a];omega
  have shape : (BatchFrame.unpack routines wire v).1=⟨(wire.headD 0).toNat+1,arities,names,data⟩ := by
    simp [BatchFrame.unpack,arities,names,data,start,ids,a,List.drop_drop,Nat.add_assoc]
  rw [shape] at decoded
  simp only [Raw.decode,guard,pure,bind,Option.bind_eq_some_iff] at decoded
  obtain ⟨_,_,_,widths,_,_,calls,accepted,match_⟩ := decoded
  have fits : ∀ byte∈arities,byte.toNat≤15 := by
    split at widths <;> try contradiction
    rename_i good
    simpa only [List.all_eq_true,decide_eq_true_eq] using good
  cases match_
  rw [←arityLen]
  have executor := model
  rw [←arityLen] at executor
  have window : Payload code arities names data (first+a) (first+ids) (first+start) :=
    ⟨section_.chunk a routines (by dsimp [a];omega),section_.chunk ids v.count (by dsimp [ids,a];omega),
      section_.chunk start v.size (by dsimp [start,ids,a];omega),arityLen ▸ model.bound,fits⟩
  apply Runtime.execute p fee call e rel v ⟨(wire.headD 0).toNat+1,names,arities,calls⟩ executor first code data f st held
    (first+a) (first+ids) (first+start) (by dsimp [a];omega) (by dsimp [ids];omega) (by dsimp [start];omega) namesLen cap dataLen
    (by dsimp [start,ids,a];omega) window encoded _ accepted
  intro g t h
  have byte := section_.pins p g code wire first (encoded g t h) 0 live
  cases wire with
  | nil => contradiction
  | cons b rest =>
    change octet g (getByte p first)=b at byte
    rw [byte];rfl

end RegScript.NanoBase.WalkBatch
