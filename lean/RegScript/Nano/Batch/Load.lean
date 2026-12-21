import RegScript.Nano.Batch.Write

namespace RegScript.NanoBase.WalkBatch
open OperandFrame ReleaseBatch CandidateProbe ControlBranch

private theorem cellFields {p : Ports n m bs cs} {f : Frame m} {id age} {c : BankCell bs cs}
    (ok : cellAt p f id age=some c) : c.age.val=age.toNat ∧ TapeInvocation.readWord f (rowSize (c.row p).pin)≤520 := by
  unfold cellAt at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i yes
  cases ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
  exact ⟨rfl,yes.2⟩

private theorem bankLoad (e : Effects σ) (banks : Bytes) (ord routine dst k : Nat) (slot : Fin 255) (value old : Nat)
    (b : UInt8) (ages : List Nat) (st : σ) (id : banks[slot.val]?=some b) (saved : ages[slot.val]?=some old) :
    let age := nextAge old value
    loadStep e banks ord routine dst k (.fromBank slot.val value) ages st=
      (if 0≤age then e.peek b.toNat age.toNat st else none).bind (fun v =>
        (debit e (1+(v.length+7)/8) 0 st).bind fun t =>
          (e.write dst v t).bind fun s => finishStep e ord routine k (ages.set slot.val age.toNat,s)) := by
  let age := nextAge old value
  simp only [loadStep,load,id,saved,bind,Option.bind_some]
  by_cases positive : 0≤age
  · simp only [age] at positive
    simp only [guard,positive,if_true,pure,Option.bind_some]
    cases e.peek b.toNat (nextAge old value).toNat st with
    | none => rfl
    | some v =>
      simp only [Option.bind_some,debit,if_true]
      cases e.debit (1+(v.length+7)/8) st with
      | none => rfl
      | some t => simp only [Option.bind_some,Option.map_some];cases e.write dst v t <;> rfl
  · change ¬0≤nextAge old value at positive
    simp [guard,positive,failure]

/-- Run a complete bank argument of a decoded record. The physical
register copy and signed cursor update refine the BATCH load, ending
in the callee when this is the record's last argument. -/
theorem Runtime.fromBank (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (e : Effects σ) (rel : Frame m → σ → Prop) {available : Nat} (model : Runtime p fee call e rel available)
    (ord routine ids off stopAt k : Nat) (dst : Fin 15) (slot : Fin 255) (old value : Nat)
    (wire tail banks : Bytes) (b : UInt8) (f : Frame m) (ages : List Nat) (st : σ)
    (h : Context p rel ord (.args routine dst.val) (k+1) off f ages st) (live : routine<available)
    (tag : TapeInvocation.readWord f (getByte p off)=slot.val+1)
    (valid : slot.val+1≤banks.length) (parsed : u32 wire=some (value,tail)) (valBound : value<2^32)
    (field : wire.length-tail.length≤stopAt-(off+1)) (room : stopAt-(off+1)≤wire.length)
    (small : stopAt<2^32) (inside : off+1≤stopAt)
    (data : ∀ j (ok : j<stopAt-(off+1)),octet f (getByte p (off+1+j))=wire[j]'(by omega))
    (id : banks[slot.val]?=some b) (pin : TapeInvocation.readWord f (getByte p (ids+slot.val))=b.toNat)
    (prior : ages[slot.val]?=some old) :
    let next := off+1+(wire.length-tail.length)
    Option.Rel (fun out x => Context p rel ord (phase routine (dst.val+1) k) k next out x.1 x.2)
      (eval (argument p fee call ids banks.length off stopAt dst.val (dst.val+(k+1))) f)
      (loadStep e banks ord routine dst.val k (.fromBank slot.val value) ages st) := by
  let next := off+1+(wire.length-tail.length)
  let age := nextAge old value
  have stored := h.2.1.age slot old prior
  have oldFit : old<2^32 := by rw [←stored];exact (bits _).isLt
  have raw : (cursorAge p.scratch slot).get f=fun i => old.testBit i.val := by
    rw [←stored];funext i;exact (number_bit f ((Register.age slot).slot p).pin i).symm
  obtain ⟨g,did,ran⟩ := bankArgument p fee call ids banks.length off stopAt (dst.val+(k+1)) dst slot old value wire tail f tag valid parsed oldFit valBound field room data raw model.source
  have local_ j (out : p.scratch.localPin j=none) := did j (by change ((p.scratch.localPin j).bind _)=none;rw [out];rfl)
  have held := model.localWrite f g st h.1 local_
  have views (r:Register) := r.saved p f g did
  have file := File.respects p (.args routine dst.val) (k+1) off f g ages h.2.1 views
  have ord_ := (views .ordinal).trans h.2.2
  have seen : TapeInvocation.readWord g (getByte p (ids+slot.val))=b.toNat := by
    rw [←pin]
    exact congrArg (fun v => (bits v).toNat) (funext fun i => local_ (getByte p (ids+slot.val) i) (model.source _))
  dsimp only
  rw [ran,seen,bankLoad e banks ord routine dst.val k slot value old b ages st id prior]
  have peek := model.peek g st b.toNat age held
  change Option.Rel _ ((cellAt p g b.toNat age).bind _)
    ((if 0≤age then e.peek b.toNat age.toNat st else none).bind _)
  rw [←peek]
  cases lookup : cellAt p g b.toNat age with
  | none => exact .none
  | some c =>
    obtain ⟨index,size⟩ := cellFields lookup
    let row := c.row p
    let val := valueOf row g
    have length : TapeInvocation.readWord g (rowSize row.pin)=val.length := value_length row g
    let fuel := 1+(val.length+7)/8
    have charge_ := model.charge g st fuel 0 held (by dsimp [fuel];change TapeInvocation.readWord g (rowSize row.pin)≤520 at size;omega) (by decide)
    simp only [Option.bind_some,Option.map_some]
    unfold copyCell
    dsimp only
    change Option.Rel _ ((run (fee (1+(TapeInvocation.readWord g (rowSize row.pin)+7)/8) 0) g).bind _)
      ((debit e fuel 0 st).bind _)
    rw [length]
    apply LoopOrdinal.bind charge_
    intro paid u good
    let after := (Register.age slot).write p c.age.val paid
    have fresh : c.age.val<2^32 := by
      unfold cellAt at lookup
      split at lookup <;> try contradiction
      rename_i range
      omega
    have act := File.respects p (.args routine dst.val) (k+1) off g paid ages file good.2.1
    have updated := File.aged p (.args routine dst.val) (k+1) off paid ages slot c.age.val fresh act
    have ident : Register.ordinal.read p after=ord := by
      change Register.ordinal.read p ((Register.age slot).write p c.age.val paid)=_
      rw [Register.read_write _ _ _ _ _ fresh];exact (good.2.1 .ordinal).trans ord_
    have alive : rel after u := model.put (.age slot) c.age.val paid u good.1
    have free : before row ((Register.age slot).slot p) := by
      intro i
      exact before_symm _ _ ((Register.age slot).storeFree p model.store) (((StoreFrame.bank c.bank cs).slots c.age).pin i)
    have contents : row.get after=row.get g := by
      rw [←good.2.2 c]
      funext i
      change ((Register.age slot).slot p).put paid _ (row.pin i)=paid (row.pin i)
      simp only [Layout.put,free i]
    have argSize : (BankProgram.decodeRow 520 (row.get after)).length≤520 := by
      rw [contents];change val.length≤520
      rw [←length];exact size
    have done_ := model.writeArgument p fee call e rel ord routine off next k dst after (ages.set slot.val c.age.val) u (row.get after)
      ⟨alive,updated,ident⟩ live (by dsimp [next];omega) argSize
    change Option.Rel _ _ (((e.write dst.val (BankProgram.decodeRow 520 (row.get after)) u)).bind _) at done_
    conv at done_ => rhs;arg 1;rw [contents]
    rw [index] at done_
    exact done_

end RegScript.NanoBase.WalkBatch
