import RegScript.Nano.Bank.PeekPlan
import RegScript.Nano.Bank.PeekSource
import RegScript.Nano.Bank.PushEffect

set_option maxRecDepth 8192

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch ReleaseMachine

def updatedValues (v : Bank) (age : Nat) (x : Bytes) := v.values.set (v.values.length-1-age) x

def replaced (id : Nat) (v : Bank) (age : Nat) (x : Bytes) (st : State) :=
  {st with banks := st.banks.set id {v with values := updatedValues v age x}}

theorem replace_source (id : Nat) (v : Bank) (dst : Fin 15) (st : State) (kind : Nat) (ord : Option Nat)
    (age : Option ReleaseControl.BankAge) (op : family kind=6) (has : st.banks[id]?=some v) :
    (bankOp ord dst.val kind id age st).map Prod.snd =
      (resolution st ord age).bind fun (n,t) =>
        if n<v.values.length ∧ v.shape.accepts (t.registers dst) then
          (WalkMeter.chargeState t (VM.units (t.registers dst).length) 0).map (replaced id v n (t.registers dst))
        else none := by
  have count : bankCount id st=some (v.values.length,st) := by
    simp [bankCount,bank,StateT.bind,bind,has];rfl
  have ordinary : (kind == 0xa2) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    subst kind
    contradiction
  unfold family at op
  simp only [bankOp,ordinary,Bool.false_and,Bool.false_eq_true,if_false,dst.isLt,guard,if_true,bind,StateT.bind,pure,StateT.pure,Option.bind_some,count,op]
  cases age <;> try rfl
  rename_i value
  change (((resolution st ord (some value)).bind (fun q => (ReleaseMachine.source ord dst.val.toUInt8 q.2).bind
    (fun x => (debit (VM.units x.1.length) x.2).bind (fun y => ReleaseMachine.replace id q.1 x.1 y.2)))).map Prod.snd)=_
  cases selected : resolution st ord (some value) with
  | none => rfl
  | some pair =>
    obtain ⟨a,t⟩ := pair
    have kept : t.banks[id]?=some v := by obtain ⟨_,rfl⟩ := resolved selected;exact has
    simp only [Option.bind_some,registerSource]
    by_cases ok : a<v.values.length ∧ v.shape.accepts (t.registers dst) <;>
      by_cases fuel : VM.units (t.registers dst).length≤t.remaining <;>
      simp [debit,ReleaseMachine.replace,bank,setBank,kept,guard,WalkMeter.chargeState,fuel,ok,
        WalkMeter.paid,updatedValues,replaced,bind,StateT.bind,failure,StateT.failure] <;> rfl

private theorem copyReplace (reg slot : Layout Width m) (apart : before reg slot) (g : Frame m) :
    eval (putRow reg slot) g =
      some (slot.put g (occupiedRow (reg.get g))) := by
  rw [putRow,Layout.eval_loadPlan,Layout.load_all reg slot apart]
  apply congrArg some
  apply congrArg (slot.put g)
  funext i
  by_cases h : i=live <;> simp [occupiedRow,h,Source.read]

theorem withWidth_eq (length width : Fin 10 → Fin m) (varPin : Fin m) (next : Nat → Plan m)
    (shape : BankStorage.Shape) (x : Bytes) (f : Frame m)
    (len : number f length=x.length) (size : number f width=shape.width)
    (flag : f varPin=shape.isVariable) (bound : shape.width≤520) :
    eval (withWidth length width varPin next) f =
      if shape.accepts x then eval (next x.length) f else none := by
  have word (pins : Fin 10 → Fin m) (k : Nat → Plan m) :
      eval (.word pins 520 k) f=if number f pins≤520 then eval (k (number f pins)) f else none := rfl
  rw [withWidth,word,len]
  by_cases small : x.length≤520
  · rw [if_pos small,word,size,if_pos bound]
    by_cases wide : x.length>shape.width
    · have no : shape.accepts x=false := by simp [BankStorage.Shape.accepts,Nat.not_le.mpr wide]
      rw [if_pos wide,no];rfl
    · rw [if_neg wide]
      by_cases equal : x.length=shape.width
      · have yes : shape.accepts x=true := by simp [BankStorage.Shape.accepts,equal]
        rw [if_pos equal,if_pos yes]
      · rw [if_neg equal]
        change (if f varPin then eval _ f else none)=_
        cases var : shape.isVariable <;> simp [flag,var,BankStorage.Shape.accepts,Nat.le_of_not_gt wide,equal]
  · have no : shape.accepts x=false := by simp [BankStorage.Shape.accepts,show ¬x.length≤shape.width by omega]
    rw [if_neg small,no];rfl

private theorem paidMap (fee : Body m) (next : Plan m) (write : Frame m → Frame m)
    (ok : ∀ g, eval next g=some (write g)) (f : Frame m) :
    eval ((Plan.action fee).seq next) f = (run fee f).map write := by
  change (run fee f).bind (eval next)=_
  rw [funext ok]
  cases run fee f <;> rfl

attribute [local irreducible] putRow withWidth

private theorem writePaid (reg slot : Layout Width m) (fee : Body m) (f : Frame m) (off : before reg slot) :
    eval ((Plan.action fee).seq (putRow reg slot)) f =
      (run fee f).map (fun g => slot.put g (occupiedRow (reg.get g))) :=
  paidMap fee (putRow reg slot) _ (copyReplace reg slot off) f

theorem replacePaid (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (dst : Fin 15)
    (age : Fin cs) (fee : Nat → Body m) (f : Frame m) (st : State) (v : Bank)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (has : st.banks[id.val]?=some v)
    (hit : age.val<v.values.length) :
    let b := StoreFrame.bank id cs
    let reg := state.inside ((StoreFrame.store bs cs).register dst)
    let slot := state.inside (b.slots age)
    let x := st.registers dst
    eval (replaceAt state b reg v.values.length age.val fee) f =
      if v.shape.accepts x then
        (run (fee (VM.units x.length)) f).map (fun g => slot.put g (occupiedRow (reg.get g)))
      else none := by
  intro b reg slot x
  have len : number f (rowSize reg.pin)=x.length :=
    (value_length reg f).trans (congrArg List.length (rep.reg dst))
  let next := fun len => (Plan.action (fee (VM.units len))).seq (putRow reg slot)
  rw [replaceAt,dif_pos ⟨hit,age.isLt⟩]
  change eval (withWidth (rowSize reg.pin) (fun i => state.pin (b.width i)) (state.pin b.variableWidth) next) f=_
  rw [withWidth_eq (rowSize reg.pin) (fun i => state.pin (b.width i)) (state.pin b.variableWidth)
    next v.shape x f len (rep.width id v has) (rep.variableWidth id v has) (rep.room id v has).2.2.2]
  cases v.shape.accepts x with
  | false => rfl
  | true => exact writePaid reg slot _ f (embedding_before state _ _ (StoreFrame.register_slot_before dst id age))

theorem replaceStore (state : Layout (StoreFrame.size bs cs) m) (id : Fin bs) (dst : Fin 15) (age : Fin cs)
    (f : Frame m) (st : State) (v : Bank) (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st)
    (has : st.banks[id.val]?=some v) (hit : age.val<v.values.length) :
    let b := StoreFrame.bank id cs
    let r := state.inside ((StoreFrame.store bs cs).register dst)
    let g := (state.inside (b.slots age)).put f (occupiedRow (r.get f))
    StoreHolds (StoreFrame.store bs cs) (state.get g) (replaced id.val v age.val (st.registers dst) st) ∧
      ∀ j,StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) id j → g j=f j := by
  intro b r g
  let values := updatedValues v age.val (st.registers dst)
  have length : values.length=v.values.length := List.length_set ..
  have rest (j : Fin (StoreFrame.size bs cs)) (off : (b.slots age).localPin j=none) : state.get g j=state.get f j := by
    simp [g,Layout.get,Layout.put,state.read_pin,off]
  have view := StoreFrame.mutation_view state id (age.val+1) f g
    (fun j _ off => rest j (off age (by omega)))
  refine ⟨StoreFrame.after_mutation state id f g st v values _ rep has (length ▸ (rep.room id v has).1) view ?_ ?_,?_⟩
  · rw [length,←rep.count id v has]
    apply congrArg (fun row : Frame 64 => (CandidateProbe.bits row).toNat)
    funext bit
    exact rest _ (before_symm _ _ (StoreFrame.slot_count_off id id age) bit)
  · intro i
    by_cases eq : i=age
    · subst i
      have get : (b.slots age).get (state.get g)=occupiedRow (r.get f) := (state.inside (b.slots age)).get_put ..
      have live_ : state.get g ((b.slots age).pin live)=true := (congrFun get live).trans (by simp [occupiedRow])
      rw [BankRegion.atAge,live_,if_pos rfl,List.getElem?_eq_getElem (by simp [length];omega),List.getElem_reverse]
      simp [valueOf,values,updatedValues]
      exact (congrArg (BankProgram.decodeRow 520) get).trans ((occupiedRow_value _).trans (rep.reg dst))
    · have row : (b.slots i).get (state.get g)=(b.slots i).get (state.get f) :=
        funext fun k => rest _ (StoreFrame.slots_before id i age eq k)
      have old := rep.ageAt id v has i
      change b.atAge (state.get f) i=v.values.reverse[i.val]? at old
      have keep : b.atAge (state.get g) i=b.atAge (state.get f) i := by
        unfold BankRegion.atAge
        rw [show state.get g ((b.slots i).pin live)=state.get f ((b.slots i).pin live) from congrFun row live]
        simp [valueOf,row]
      rw [keep,old]
      by_cases live_ : i.val<v.values.length
      · have different : v.values.length-1-age.val≠v.values.length-1-i.val := by
          intro e;exact eq (Fin.ext (by omega))
        simp [live_,values,updatedValues,List.getElem_reverse,different]
      · simp [length,Nat.le_of_not_gt live_]
  · intro j off
    change (state.inside (b.slots age)).put f _ j=f j
    rw [Layout.put,show (state.inside (b.slots age)).localPin j=none from off.2.2 age]

theorem fitReplaced (bs cs id age : Nat) (st : State) (v : Bank) (has : st.banks[id]?=some v)
    (fit : StoreFrame.fits bs cs st) (x : Bytes) (width : x.length≤520) :
    StoreFrame.fits bs cs (replaced id v age x st) := by
  simp only [StoreFrame.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at fit ⊢
  obtain ⟨ix,eq⟩ := List.getElem?_eq_some_iff.mp has
  have valid := fit.2 v (eq ▸ List.getElem_mem ix)
  simp only [StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  refine ⟨⟨by simpa [replaced] using fit.1.1,fit.1.2⟩,?_⟩
  intro b installed
  rcases List.mem_or_eq_of_mem_set installed with keep|rfl
  · exact fit.2 b keep
  · simp only [StoreFrame.validBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,updatedValues,List.length_set]
    refine ⟨valid.1,?_⟩
    intro w member
    rcases List.mem_or_eq_of_mem_set member with old|rfl
    · exact valid.2 w old
    · exact width

end RegScript.NanoBase.WalkBank
