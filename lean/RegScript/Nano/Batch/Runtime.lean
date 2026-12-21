import RegScript.Nano.Batch.Registers
import RegScript.Nano.Batch.Peek

namespace RegScript.NanoBase.WalkBatch
open OperandFrame ReleaseBatch ControlBranch CandidateProbe

abbrev Context (p : Ports n m bs cs) (rel : Frame m → σ → Prop) (ord : Nat) : VisitState m σ := fun ph k off f as s =>
  rel f s ∧ File p ph k off f as ∧ Register.ordinal.read p f=ord

def debit (e : Effects σ) (fuel dispatch : Nat) (st : σ) :=
  (e.debit fuel st).map (fun paid => if dispatch=0 then paid else e.dispatch paid)

/-- Each primitive operates on the same persistent frame. A routine
call preserves the caller's BATCH registers while mutating registers,
banks, stream, fee counters and transaction context. -/
structure Runtime (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop) (available : Nat) : Prop where
  bound : available≤255
  source : before p.source p.scratch
  inputStore : before p.source p.state
  store : before p.state p.scratch
  localWrite : ∀ f g st,rel f st → (∀ j,p.scratch.localPin j=none → g j=f j) → rel g st
  charge : ∀ f st fuel dispatch,rel f st → fuel<2^32 → dispatch≤1 →
    Option.Rel (fun g t => rel g t ∧ (∀ r:Register,r.read p g=r.read p f) ∧ ∀ c:BankCell bs cs,(c.row p).get g=(c.row p).get f)
      (run (fee fuel dispatch) f) (debit e fuel dispatch st)
  write : ∀ f st (dst : Fin 15) row,rel f st → (BankProgram.decodeRow 520 row).length≤520 →
    Option.Rel rel (some ((p.state.inside ((StoreFrame.store bs cs).register dst)).put f row))
      (e.write dst.val (BankProgram.decodeRow 520 row) st)
  peek : ∀ f st id age,rel f st → (cellAt p f id age).map (fun c => valueOf (c.row p) f)=
    (if 0≤age then e.peek id age.toNat st else none)
  invoke : ∀ f st id ord,rel f st → id<available → Register.ordinal.read p f=ord →
    Option.Rel (fun g t => rel g t ∧ ∀ r:Register,r.read p g=r.read p f)
      (eval (call id (visitOrdinal p.scratch)) f) (e.call id ord st)

private theorem outside (p : Ports n m bs cs) (r : Register) (j : Fin m) (out : p.scratch.localPin j=none) :
    (r.slot p).localPin j=none := by
  change (((p.scratch.localPin j).bind _).bind _)=none
  rw [out];rfl

theorem Register.saved (p : Ports n m bs cs) (r : Register) (f g : Frame m)
    (keep : ∀ j,(ageMath p).localPin j=none → g j=f j) : r.read p g=r.read p f :=
  congrArg (fun v => (bits v).toNat) (funext (fun i => keep ((r.slot p).pin i) (r.mathFree p i)))

theorem Register.storeFree (p : Ports n m bs cs) (r : Register) (apart : before p.state p.scratch) :
    before (r.slot p) p.state := before_symm _ _ (fun i => outside p r _ (apart i))

theorem Register.afterRow (p : Ports n m bs cs) (r : Register) (apart : before p.state p.scratch)
    (dst : Fin 15) (f : Frame m) (row : Frame Width) :
    r.read p ((p.state.inside ((StoreFrame.store bs cs).register dst)).put f row)=r.read p f := by
  apply congrArg (fun v => (bits v).toNat)
  funext i
  have free := outside_embedding p.state ((StoreFrame.store bs cs).register dst) (r.slot p) (r.storeFree p apart) i
  change (p.state.inside _).put f row ((r.slot p).pin i)=_
  simp only [Layout.put,show (p.state.inside _).localPin ((r.slot p).pin i)=none from free]

theorem Runtime.put {p : Ports n m bs cs} {fee : Nat → Nat → Body m} {call : Nat → Layout 8 m → Plan m}
    {e : Effects σ} {rel : Frame m → σ → Prop} {available : Nat} (model : Runtime p fee call e rel available) (r : Register) (v : Nat) (f : Frame m) (s : σ) (h : rel f s) :
    rel (r.write p v f) s := by
  apply model.localWrite f _ s h
  intro j out
  simp only [Register.write,Layout.put,outside p r j out]

private theorem mapRight {x : Option α} {y : Option β} (related : Option.Rel r x y) (step : β → γ)
    (imp : ∀ a b,r a b → q a (step b)) : Option.Rel q x (y.map step) := by
  cases related with | none => exact .none | some h => exact .some (imp _ _ h)

/-- Final arguments and zero-arity records enter the selected routine.
The ordinal is its live byte slot. The next record sees the post-call
store and exactly the caller's previous control registers. -/
theorem Runtime.finish (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop) {available : Nat} (model : Runtime p fee call e rel available)
    (ord id dst k next : Nat) (f : Frame m) (ages : List Nat) (st : σ) (live : id<available)
    (state : Context p rel ord (phase id dst k) k next f ages st) :
    Option.Rel (fun g x => Context p rel ord (phase id dst k) k next g x.1 x.2)
      (if k=0 then eval (call id (visitOrdinal p.scratch)) f else some f) (finishStep e ord id k (ages,st)) := by
  by_cases done_ : k=0
  · rw [if_pos done_,finishStep,if_pos done_]
    have selected := model.invoke f st id ord state.1 live state.2.2
    apply mapRight selected
    intro g t answer
    exact ⟨answer.1,File.respects p _ k next f g ages state.2.1 answer.2,(answer.2 .ordinal).trans state.2.2⟩
  · rw [if_neg done_,finishStep,if_neg done_];exact .some state

private theorem openOrdinal (p : Ports n m bs cs) (id argc next : Nat) (f : Frame m)
    (idFit : id<256) (arityFit : argc<16) (cursorFit : next<2^32) :
    Register.ordinal.read p (opened p f id argc next)=Register.ordinal.read p f := by
  change Register.ordinal.read p (Register.pc.write p next (Register.dest.write p 0 (Register.arity.write p argc (Register.routine.write p id f))))=_
  simp only [Register.read_write .ordinal .pc p next _ cursorFit,Register.read_write .ordinal .dest p 0 _ (by decide),
    Register.read_write .ordinal .arity p argc _ arityFit,Register.read_write .ordinal .routine p id _ idFit]
  rfl

/-- A decoded record, including an argument-free one, takes the
corresponding release step on the live frame. -/
theorem Runtime.header (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop) {available : Nat} (model : Runtime p fee call e rel available)
    (ord arities routines off finish id argc : Nat) (f : Frame m) (ages : List Nat) (st : σ)
    (wire rest : Bytes) (h : Context p rel ord .ready 0 off f ages st)
    (maxID : routines≤255) (live : id<routines) (active : id<available) (arity : argc≤15) (stopBound : finish<2^32)
    (parse : u32 wire=some (id,rest)) (end_ : off+wire.length=finish)
    (data : ∀ j (ok:j<finish-off),octet f (getByte p (off+j))=wire[j]'(by omega))
    (width : TapeInvocation.readWord f (getByte p (arities+id))=argc) :
    Option.Rel (fun g x => Context p rel ord (phase id 0 argc) argc (finish-rest.length) g x.1 x.2)
      (eval (header p fee call arities routines off finish) f) (openStep e ord id argc ages st) := by
  have suffix := (u32_suffix parse).length_le
  have off' : off+(wire.length-rest.length)=finish-rest.length := by omega
  rw [header_eq p fee call arities routines off finish f wire rest id argc maxID live arity parse
    (by omega) (by omega) data width,off']
  have charged := model.charge f st 1 1 h.1 (by decide) (by decide)
  let after := fun t => finishStep e ord id argc (ages,t)
  have billing : openStep e ord id argc ages st=(debit e 1 1 st).bind after := by
    unfold debit openStep
    cases e.debit 1 st <;> rfl
  rw [billing]
  apply LoopOrdinal.bind charged
  intro g t paid
  have local_ := model.put .pc (finish-rest.length) _ t
    (model.put .dest 0 _ t (model.put .arity argc _ t (model.put .routine id g t paid.1)))
  have file := File.opened p off id argc (finish-rest.length) g ages
    (File.respects p .ready 0 off f g ages h.2.1 paid.2.1) (by omega) (by omega) (by omega)
  have ord_ := (openOrdinal p id argc (finish-rest.length) g (by omega) (by omega) (by omega)).trans ((paid.2.1 .ordinal).trans h.2.2)
  exact model.finish p fee call e rel ord id 0 argc _ _ ages t active ⟨local_,file,ord_⟩

end RegScript.NanoBase.WalkBatch
