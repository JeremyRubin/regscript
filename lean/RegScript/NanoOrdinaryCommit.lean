import RegScript.NanoOrdinaryMounted
import RegScript.NanoMeteredCall

namespace RegScript.NanoBase.OrdinaryFrame
open CandidateProbe OperandFrame ReleaseMachine

private theorem keep (r : Layout n m) (w : Layout k m) (off : before r w) (f : Frame m) (v : Frame k) :
    r.get (w.put f v)=r.get f := by funext i;simp [Layout.get,Layout.put,off i]

private theorem snapshotSame (w : WriteInputs m cs) (f : Frame m) (st : State) (h : WriteHolds w f st) :
    snapshot w f st=st := by
  have banks : st.banks.modifyHead (fun b => {b with values:=stackValues w f})=st.banks := by
    cases eq : st.banks with
    | nil => rfl
    | cons b bs =>
      have hv := h.values b (show st.banks.head?=some b by rw [eq];rfl)
      rw [hv];rfl
  rw [snapshot,show (fun i => valueOf (w.register i) f)=st.registers from funext h.reg,banks]

private theorem snapshotMeter (w : WriteInputs m cs) (meter : Layout n m) (st : State) (f : Frame m) (v : Frame n)
    (free : ∀ i, stable w (meter.pin i)) : snapshot w (meter.put f v) st=snapshot w f st := by
  have beforeR {k : Nat} (r : Layout k m) (off : ∀ i,r.localPin (meter.pin i)=none) := keep r meter (before_symm _ _ off) f v
  have counts : number (meter.put f v) w.count.pin=number f w.count.pin :=
    congrArg (fun x => (bits x).toNat) (beforeR w.count (fun i => (free i).2.1))
  have slots (i) : valueOf (w.slots i) (meter.put f v)=valueOf (w.slots i) f :=
    congrArg (BankProgram.decodeRow 520) (beforeR (w.slots i) (fun j => (free j).2.2 i))
  have vals : stackValues w (meter.put f v)=stackValues w f := by
    unfold stackValues;rw [counts];dsimp only;apply congrArg List.reverse
    apply List.map_congr_left
    intro r mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take mem)
    exact slots i
  have regs : (fun i => valueOf (w.register i) (meter.put f v))=fun i => valueOf (w.register i) f :=
    funext fun i => congrArg (BankProgram.decodeRow 520) (beforeR (w.register i) (fun j => (free j).1 i))
  simp only [snapshot,regs,vals]

def observation (op : OrdinaryRow.Op) (bs cs : Nat) (stack : 0<bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (st : State) (f : Frame m) :=
  let c := ExecMeter.unpack (bits ((embedding store (StoreFrame.counters bs cs)).get f))
  ((),snapshot (writer op bs cs stack store temp) f (MeteredCall.recover false st c))

attribute [local irreducible] selected materialize calculate evalWrite written

theorem committed (op : OrdinaryRow.Op) (bs cs : Nat) (stack : 0<bs) (store : Layout (StoreFrame.size bs cs) m)
    (temp : Layout (width op) m) (off : before store temp) (f : Frame m) (u : Frame (width op))
    (st paid : State) (dst : Nat)
    (meter : MeteredCall.recover false st (ExecMeter.unpack (bits ((next op).get u)))=paid)
    (stored : StoreHolds (StoreFrame.store bs cs) (store.get f) paid)
    (wire : number (store.get f) (StoreFrame.instructionByte bs cs 3)=dst) :
    (commit op bs cs stack store temp f u).map (observation op bs cs stack store temp st) =
      if OrdinaryRow.writes op then ReleaseMachine.write dst (valueOf (row op) u) paid else some ((),paid) := by
  let w := writer op bs cs stack store temp
  let q := embedding store (StoreFrame.counters bs cs)
  let g := temp.put f u
  have s : store.get g=store.get f := keep store temp off f u
  have live : StoreHolds (StoreFrame.store bs cs) (store.get g) paid := s ▸ stored
  have h : WriteHolds w g paid := (live.embed store g).writer _ stack _ _
  have separation : before (embedding temp (row op)) store := fun i => (before_symm _ _ off) ((row op).pin i)
  have apart : WriteApart w := StoreFrame.writer_apart bs cs stack store _ separation _
  have target : number g w.dst=dst := by change number (store.get g) _=_;rw [s];exact wire
  have value : valueOf w.value g=valueOf (row op) u := by
    change BankProgram.decodeRow 520 ((embedding temp (row op)).get (temp.put f u))=_
    rw [embedding_get,Layout.get_put];rfl
  let send := (if OrdinaryRow.writes op then evalWrite w else some) g
  have receipt : send.map (fun z => ((),snapshot w z paid))=
      if OrdinaryRow.writes op then ReleaseMachine.write dst (valueOf (row op) u) paid else some ((),paid) := by
    unfold send
    split
    · rw [←evalWrite_eq w g apart.valueReg apart.slots,write_release w g paid dst apart h target,value]
    · simp [snapshotSame w g paid h]
  have outside (i : Fin (width op)) : stable w (temp.pin i) :=
    StoreFrame.stable_outside _ _ stack _ _ _ ((before_symm _ _ off) i)
  have countersFree (i : Fin 128) : stable w (q.pin i) := by
    change stable w (store.pin ((StoreFrame.counters bs cs).pin i))
    rw [←StoreFrame.counterResult_pin]
    exact StoreFrame.stable_pin store stack _ _ _ (StoreFrame.counter_free ⟨0,stack⟩ cs _)
  rw [←receipt]
  change (send.map (fun z => q.put z ((embedding temp (next op)).get z))).map _=_
  cases sent : send with
  | none => rfl
  | some z =>
    have rest : temp.get z=temp.get g := by
      dsimp only [send] at sent
      split at sent
      · simp only [evalWrite] at sent
        cases move : (destination w).eval g with
        | none => simp [move] at sent
        | some d =>
          rw [move,Option.map_some,Option.some.injEq] at sent
          subst z;exact funext fun i => written_other _ _ _ _ (outside i)
      · cases sent;rfl
    have c : (embedding temp (next op)).get z=(next op).get u := by rw [embedding_get,rest];simp [g]
    simp only [Option.map_some,c,observation]
    apply congrArg some
    change ((),snapshot w (q.put z ((next op).get u)) (MeteredCall.recover false st (ExecMeter.unpack (bits (q.get (q.put z ((next op).get u)))))))=_
    rw [Layout.get_put,meter,snapshotMeter w q paid z _ countersFree]

end RegScript.NanoBase.OrdinaryFrame

namespace RegScript.NanoBase.OrdinaryRow
open OperandFrame ReleaseMachine

private theorem paymentCost (op : Op) (st : State) (x y : Bytes) (l r : Nat) :
    payment op st x y l r=ArithmeticCharge.paid st false l r (cost op x y) := by
  unfold payment
  rw [ArithmeticCharge.pay_add]
  unfold ArithmeticCharge.paid
  simp only [Bool.toNat_false,Nat.add_zero,bind]
  by_cases readers : l+r≤st.remaining
  · simp only [debit,if_pos readers,Option.map_some,Option.bind_some]
    by_cases enough : cost op x y≤st.remaining-(l+r)
    · simp [show cost op x y≤st.remaining-l-r by omega,show l+r+cost op x y≤st.remaining by omega,Nat.sub_add_eq]
    · simp [enough,show ¬l+r+cost op x y≤st.remaining by omega]
  · simp [debit,readers,show ¬l+r+cost op x y≤st.remaining by omega]

theorem fields (op : Op) (st t : State) (x y : Bytes) (l r : Nat) (bound : st.remaining<2^32)
    (h : payment op st x y l r=some t) :
    MeteredCall.recover false st (ExecMeter.ofState t)=t ∧ st.registers=t.registers ∧ st.banks=t.banks := by
  rw [paymentCost] at h
  refine ⟨MeteredCall.recover_paid false st t l r _ bound h,?_⟩
  simp only [ArithmeticCharge.paid,debit,bind] at h
  split at h <;> try contradiction
  cases h;exact ⟨rfl,rfl⟩

def approved (op : Op) (st : State) (x y : Bytes) (l r : Nat) := if valid op x then payment op st x y l r else none

def send (op : Op) (dst : Nat) (x y : Bytes) (st : State) := if writes op then write dst (result op x y) st else some ((),st)

theorem publish_eq (op : Op) (st : State) (dst : Nat) (x y : Bytes) (l r : Nat) :
    (approved op st x y l r).bind (send op dst x y)=(pay st l r).bind (publish op dst x y) := by
  cases funds : pay st l r with
  | none =>
    simp only [approved,payment,bind,funds,Option.bind_none]
    split <;> rfl
  | some u =>
    unfold approved payment publish send
    simp only [funds,bind,Option.bind_some,StateT.bind]
    cases paid : debit (cost op x y) u with
    | none => split <;> rfl
    | some t =>
      obtain ⟨_,t⟩ := t
      cases op <;> simp only [writes,valid,if_true,Bool.false_eq_true,if_false,Option.bind_some] <;> try rfl
      by_cases ok : scriptTruthy x=true <;> simp only [guard,ok,↓reduceIte] <;> rfl

end RegScript.NanoBase.OrdinaryRow
