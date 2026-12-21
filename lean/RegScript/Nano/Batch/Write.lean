import RegScript.Nano.Batch.Runtime

namespace RegScript.NanoBase.WalkBatch
open OperandFrame ReleaseBatch CandidateProbe ControlBranch

private theorem existsOfSome (h : Option.Rel r (some x) y) : ∃ z,y=some z ∧ r x z := by
  cases h with | some ok => exact ⟨_,rfl,ok⟩

theorem Runtime.writeArgument (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop) {available : Nat} (model : Runtime p fee call e rel available)
    (ord id off next k : Nat) (dst : Fin 15) (f : Frame m) (ages : List Nat) (st : σ) (row : Frame Width)
    (h : Context p rel ord (.args id dst.val) (k+1) off f ages st) (live : id<available)
    (pos : next<2^32) (size : (BankProgram.decodeRow 520 row).length≤520) :
    let dest := p.state.inside ((StoreFrame.store bs cs).register dst)
    let g := advance p (dest.put f row) next (dst.val+1)
    Option.Rel (fun out x => Context p rel ord (phase id (dst.val+1) k) k next out x.1 x.2)
      (continueAfter p call g dst.val (dst.val+(k+1)))
      ((e.write dst.val (BankProgram.decodeRow 520 row) st).bind (fun u => finishStep e ord id k (ages,u))) := by
  let dest := p.state.inside ((StoreFrame.store bs cs).register dst)
  let put := dest.put f row
  let g := advance p put next (dst.val+1)
  have fit : dst.val+1<2^Register.dest.width := by have := dst.isLt;change dst.val+1<16;omega
  dsimp only
  obtain ⟨u,wrote,held⟩ := existsOfSome (model.write f st dst row h.1 size)
  have views (r : Register) : r.read p put=r.read p f := r.afterRow p model.store dst f row
  have active := File.respects p (.args id dst.val) (k+1) off f put ages h.2.1 views
  have advanced := File.advanced p id dst.val k off next put ages active fit pos
  have seen (r : Register) : r.read p g=if r=.dest then dst.val+1 else if r=.pc then next else r.read p f := by
    change r.read p (Register.dest.write p (dst.val+1) (Register.pc.write p next put))=_
    simp only [Register.read_write r .dest p (dst.val+1) _ fit,Register.read_write r .pc p next put pos,views]
  have gheld : rel g u := model.put .dest (dst.val+1) _ u (model.put .pc next put u held)
  have go : Register.ordinal.read p g=ord := (seen .ordinal).trans h.2.2
  have routine : TapeInvocation.readWord g (routineId p.scratch).pin=id := (seen .routine).trans h.2.1.selection.1
  have last : dst.val+1=dst.val+(k+1) ↔ k=0 := by omega
  rw [wrote,Option.bind_some]
  change Option.Rel _ (continueAfter p call g dst.val (dst.val+(k+1))) _
  simp only [continueAfter,last,routine,show id≤254 by have := model.bound;omega,if_true]
  exact model.finish p fee call e rel ord id (dst.val+1) k next g ages u live ⟨gheld,advanced,go⟩

/-- Loading a literal uses the actual frame slice as the release
argument, including its byte-dependent fee and its destination row. -/
theorem Runtime.literal (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop) {available : Nat} (model : Runtime p fee call e rel available)
    (ord id bankStart count off stopAt k : Nat) (dst : Fin 15) (size : Nat) (wire suffix code banks : Bytes)
    (f : Frame m) (ages : List Nat) (st : σ) (h : Context p rel ord (.args id dst.val) (k+1) off f ages st)
    (live : id<available) (mode : octet f (getByte p off)=0) (parsed : ReleaseBatch.u32 wire=some (size,suffix)) (fits : size≤520)
    (field : wire.length-suffix.length≤stopAt-(off+1)) (room : stopAt-(off+1)≤wire.length)
    (data : ∀ j (ok : j<stopAt-(off+1)),octet f (getByte p (off+1+j))=wire[j]'(by omega))
    (limit : off+1+(wire.length-suffix.length)+size≤stopAt) (inCode : stopAt≤code.length) (small : stopAt<2^32)
    (encoded : ∀ g u,rel g u → UlebSelect.Encoded p.bytes (p.source.get g) code) :
    let start := off+1+(wire.length-suffix.length)
    let next := start+size
    let value := (code.drop start).take size
    Option.Rel (fun out x => Context p rel ord (phase id (dst.val+1) k) k next out x.1 x.2)
      (eval (argument p fee call bankStart count off stopAt dst.val (dst.val+(k+1))) f)
      (loadStep e banks ord id dst.val k (.literal value) ages st) := by
  let start := off+1+(wire.length-suffix.length)
  let next := start+size
  let value := (code.drop start).take size
  have length : value.length=size := by simp [value,List.length_take,List.length_drop,start];omega
  let fuel := 1+(size+7)/8
  have charged := model.charge f st fuel 0 h.1 (by dsimp [fuel];omega) (by decide)
  have paidBytes g (paid : run (fee fuel 0) f=some g) : UlebSelect.Encoded p.bytes (p.source.get g) code := by
    rw [paid] at charged
    obtain ⟨t,_,good⟩ := existsOfSome charged
    exact encoded g t good.1
  dsimp only
  rw [WalkBatch.literal p fee call bankStart count off stopAt _ dst size wire suffix code f mode parsed fits field room data limit inCode
    (outside_embedding p.state _ _ model.inputStore) paidBytes]
  have trueLen : (BankProgram.decodeRow 520 (BankProgram.encodeValue 520 value))=value :=
    BankProgram.decode_encode 520 value (by omega) (by omega)
  change Option.Rel _ ((run (fee fuel 0) f).bind _) _
  have spec : loadStep e banks ord id dst.val k (.literal value) ages st=
      (debit e fuel 0 st).bind (fun paid =>
        (e.write dst.val value paid).bind (fun u => finishStep e ord id k (ages,u))) := by
    simp only [loadStep,load,bind,Option.bind_some,length,fuel,debit]
    cases e.debit (1+(size+7)/8) st with
    | none => rfl
    | some t => simp only [Option.bind_some,Option.map_some,if_true];cases e.write dst.val value t <;> rfl
  rw [spec]
  apply LoopOrdinal.bind charged
  intro g t pay
  have file := File.respects p (.args id dst.val) (k+1) off f g ages h.2.1 pay.2.1
  have order := (pay.2.1 .ordinal).trans h.2.2
  have done_ := model.writeArgument p fee call e rel ord id off next k dst g ages t (BankProgram.encodeValue 520 value)
    ⟨pay.1,file,order⟩ live (by dsimp [next,start];omega) (by rw [trueLen,length];exact fits)
  rwa [trueLen] at done_

end RegScript.NanoBase.WalkBatch
