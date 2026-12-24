import RegScript.Nano.Batch.Write

namespace RegScript.NanoBase.WalkBatch
open ReleaseBatch ControlBranch TapeInvocation

variable {p : Ports n m bs cs} {fee : Fee m} {call : Invoke m} {e : Effects σ}
  {rel : Frame m → σ → Prop} {d : ReleaseControl.Directory} {code : Bytes}

theorem Runtime.recordInfo (model : Runtime p fee call e rel d code) (f : Frame m) (st : σ)
    (held : rel f st) (id : UInt8) (wire rest : Bytes) (c : Call)
    (parsed : record (ReleaseControl.arities d) d.cursorBanks.length (id::wire) = some (c,rest)) :
    ∃ h : id.toNat<255,c.id=id.toNat ∧ id.toNat<d.routines.length ∧
      ∃ a,a≤15 ∧ readWord f (p.arity ⟨id.toNat,h⟩)=a ∧
      readArgs d.cursorBanks.length a wire=some (c.arguments,rest) := by
  have fits := model.valid.routines
  have size := model.valid.arities
  have bound := BatchContext.record_bound parsed
  simp only [record,ReleaseControl.arities,List.getElem?_map,bind,Option.bind_eq_some_iff,Prod.exists] at parsed
  obtain ⟨b,found,args,_,arg,rfl,rfl⟩ := parsed
  dsimp only at bound
  have small : id.toNat<255 := by omega
  obtain ⟨a,present,rfl⟩ := Option.map_eq_some_iff.mp found
  have cap := model.valid.arity a (List.mem_of_getElem? present)
  refine ⟨small,rfl,by omega,a,cap,model.arity f st held _ _ present,?_⟩
  simpa [Nat.mod_eq_of_lt (by omega : a<256)] using arg

private theorem chargeBind {r : α → β → Prop} {s : γ → δ → Prop} {x : Option α} {y : Option β}
    {u : α → Option γ} {v : β → Option δ} {dispatch : β → β}
    (first : Option.Rel r x (y.map dispatch))
    (step : ∀ a b, r a b → Option.Rel s (u a) (v b)) :
    Option.Rel s (x.bind u) (y.bind fun b => v (dispatch b)) := by
  have both := LoopOrdinal.bind first step
  rw [Option.bind_map] at both
  exact both

theorem Runtime.records (model : Runtime p fee call e rel d code) (marker : Nat → Bool)
    (f : Frame m) (st : σ) (held : rel f st) (off endPos fuel n : Nat) (wire rest : Bytes)
    (calls : List Call) (seg : Section code off wire)
    (parsed : ReleaseBatch.records (ReleaseControl.arities d) d.cursorBanks.length marker n wire =
      some (.parsed calls rest))
    (room : endPos=off+(wire.length-rest.length)) (enough : wire.length-rest.length≤fuel) :
    Option.Rel rel (eval (WalkBatch.records p fee call endPos fuel off) f) (visit e d.cursorBanks calls st) := by
  induction n generalizing off wire calls f st fuel with
  | zero => cases wire <;> contradiction
  | succ n ih =>
    cases wire with
    | nil => contradiction
    | cons id wire =>
      have header : readWord f (getByte p off)=id.toNat :=
        congrArg UInt8.toNat (Section.pins p f code (id::wire) off seg (model.encoded f st held) 0 (by simp))
      simp only [List.length_cons] at enough room
      rw [ReleaseBatch.records] at parsed
      split at parsed
      · rename_i done
        cases parsed
        cases fuel with
        | zero => omega
        | succ fuel =>
          rw [WalkBatch.records,selectWord _ _ _ _ _ header (by simp [done]),if_pos (by simp [done]),if_pos (by omega)]
          exact .some held
      simp only [bind,Option.bind_eq_some_iff,Prod.exists] at parsed
      obtain ⟨c,next,recOk,tail⟩ := parsed
      split at tail
      · cases tail
      obtain ⟨result,got,hit⟩ := Option.bind_eq_some_iff.mp tail
      cases result with
      | marker => cases hit
      | parsed cs suffix =>
        cases hit
        obtain ⟨small,key,valid,a,cap,arity,arg⟩ := model.recordInfo f st held _ _ _ _ recOk
        have bound := (records_suffix got).length_le
        have size := (args_suffix _ _ _ _ _ arg).length_le
        cases fuel with
        | zero => omega
        | succ fuel =>
          rw [WalkBatch.records,selectWord _ _ _ _ _ header (by omega),if_neg (by omega),dif_pos small,
            selectWord _ _ _ _ _ arity cap,eval,eval,visit,ReleaseBatch.invoke]
          have paid := model.charge _ _ 1 1 held (by decide) (by decide)
          simp only [debit,if_neg (by decide : ¬1=0)] at paid
          simp only [bind,Option.bind_assoc]
          apply chargeBind (v := fun t => (loadArgs e d.cursorBanks c.arguments 0 t).bind
            (fun u => (e.call c.id u).bind (visit e d.cursorBanks cs))) paid
          intro g t hold
          apply model.arguments g t hold.1 0 a (off+1) endPos wire next c.arguments seg.tail arg
            (by omega) (by omega) (by omega)
          intro g t hg
          rw [eval,key]
          apply LoopOrdinal.bind (model.invoke _ _ _ hg valid)
          intro g t hg
          apply ih g t hg _ fuel next cs (seg.tail.suffix (args_suffix _ _ _ _ _ arg)) got (by omega) (by omega)

theorem Runtime.batch (model : Runtime p fee call e rel d code) (marker : Nat → Bool)
    (f : Frame m) (st : σ) (held : rel f st) (pc width : Nat) (wire rest : Bytes)
    (b : ReleaseBatch.Batch) (seg : Section code (pc+1) wire)
    (parsed : read (ReleaseControl.arities d) d.cursorBanks marker wire = some (.parsed b rest))
    (room : width=1+wire.length-rest.length) :
    Option.Rel rel (eval (plan p fee 93 pc width call) f) (execute e b st) := by
  have extent := (read_suffix parsed).length_le
  obtain ⟨_,banks,_,ok⟩ := read_records parsed
  rw [plan,if_pos rfl,execute,banks]
  exact model.records _ _ _ held _ _ _ _ wire rest _ seg ok (by omega) (by omega)

end RegScript.NanoBase.WalkBatch
