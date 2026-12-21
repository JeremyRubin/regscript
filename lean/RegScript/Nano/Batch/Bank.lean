import RegScript.Nano.Batch.Literal
import RegScript.Nano.Batch.Space

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkBatch
open ControlBranch OperandFrame CandidateProbe

/-- A successful BATCH lookup identifies the physical row whose contents
are copied after the length-dependent debit. -/
structure BankCell (bs cs : Nat) where
  bank : Fin bs
  age : Fin cs

def BankCell.row (c : BankCell bs cs) (p : Ports n m bs cs) :=
  p.state.inside ((StoreFrame.bank c.bank cs).slots c.age)

def cellAt (p : Ports n m bs cs) (f : Frame m) (id : Nat) (age : Int) : Option (BankCell bs cs) :=
  if 0≤age ∧ age≤(min (cs-1) (2^32-1) : Nat) then
    if a : age.toNat<cs then
      if b : id<bs then
        let c : BankCell bs cs := ⟨⟨id,b⟩,⟨age.toNat,a⟩⟩
        if f (p.state.pin (StoreFrame.bank c.bank cs).present) && f ((c.row p).pin live) &&
            decide (TapeInvocation.readWord f (rowSize (c.row p).pin)≤520) then some c else none
      else none
    else none
  else none

private def writeNumber (slot : Layout k m) (x : Nat) := slot.link (Product.constant fun i => x.testBit i.val)
private theorem writeNumber_eq (slot : Layout k m) (v : Nat) (f : Frame m) :
    run (writeNumber slot v) f=some (slot.put f (fun i => v.testBit i.val)) := by
  rw [writeNumber,Layout.link_eq,Product.constant_eq];rfl

def copyCell (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (f : Frame m) (slot : Fin 255) (dst : Fin 15) (argc next : Nat) (c : BankCell bs cs) : Option (Frame m) := do
  let row := c.row p
  let len := TapeInvocation.readWord f (rowSize row.pin)
  let paid ← run (fee (1+(len+7)/8) 0) f
  let aged := (cursorAge p.scratch slot).put paid (fun i => c.age.val.testBit i.val)
  let stored := (p.state.inside ((StoreFrame.store bs cs).register dst)).put aged (row.get aged)
  continueAfter p call (advance p stored next (dst.val+1)) dst.val argc

private def copyPlan (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (slot : Fin 255) (dst : Fin 15) (argc next : Nat) (c : BankCell bs cs) (len : Nat) : Plan m :=
  let reg := p.state.inside ((StoreFrame.store bs cs).register dst)
  .seq (.action (fee (1+(len+7)/8) 0)) (.seq (.action (writeNumber (cursorAge p.scratch slot) c.age.val))
    (.seq (.action ((c.row p).load reg (fun i => .pin i) (List.finRange _)))
      (.seq (.seq (.action ((writeNumber (byteCursor p.scratch) next).seq (writeNumber (destination p.scratch) (dst.val+1))))
        (if dst.val+1=argc then Plan.word (routineId p.scratch).pin 254 (fun id => call id (visitOrdinal p.scratch)) else TapeWalk.skip)) TapeWalk.skip)))

private theorem copyPlan_eq (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (slot : Fin 255) (dst : Fin 15) (argc next : Nat) (c : BankCell bs cs) (f : Frame m) :
    eval (copyPlan p fee call slot dst argc next c (TapeInvocation.readWord f (rowSize (c.row p).pin))) f=
      copyCell p fee call f slot dst argc next c := by
  let reg := p.state.inside ((StoreFrame.store bs cs).register dst)
  have apart : before (c.row p) reg := embedding_before p.state _ _ (before_symm _ _ (StoreFrame.register_slot_before dst c.bank c.age))
  unfold copyPlan copyCell
  simp only [eval,run,writeNumber_eq,bind]
  change ((run (fee _ 0) f).bind fun g => _)=(run (fee _ 0) f).bind _
  congr 1
  funext paid
  let aged := (cursorAge p.scratch slot).put paid (fun i => c.age.val.testBit i.val)
  have copied := Layout.load_all (c.row p) reg apart (fun i => Source.pin i) aged
  change run _ aged=some (reg.put aged ((c.row p).get aged)) at copied
  change (run _ aged).bind _=_
  rw [copied,Option.bind_some]
  simp only [writeNumber_eq,Option.bind_some]
  change ((eval (if dst.val+1=argc then Plan.word (routineId p.scratch).pin 254 (fun id => call id (visitOrdinal p.scratch)) else TapeWalk.skip) _).bind some)=_
  have identity (x : Option (Frame m)) : x.bind some=x := by cases x <;> rfl
  rw [identity]
  by_cases done_ : dst.val+1=argc <;> simp only [continueAfter,done_,if_true,if_false] <;> rfl

private def selectCell (p : Ports n m bs cs) (ids : Nat) (slot : Fin 255) (k : BankCell bs cs → Nat → Plan m) (a : Nat) : Plan m :=
  if within : a<cs then
    .word (getByte p (ids+slot.val)) (bs-1) fun id =>
      if valid : id<bs then
        let c : BankCell bs cs := ⟨⟨id,valid⟩,⟨a,within⟩⟩
        .branch (p.state.pin (StoreFrame.bank c.bank cs).present)
          (.branch ((c.row p).pin live) (.word (rowSize (c.row p).pin) 520 (k c)) TapeWalk.reject) TapeWalk.reject
      else TapeWalk.reject
  else TapeWalk.reject

/-- Only these arithmetic lanes are written while resolving a delta.
The pending record, source ordinals and all cursor ages stay live. -/
def ageMath (p : Ports n m bs cs) := p.scratch.inside (Product.right (32+4+4+8+8+255*32) (64+(33+BatchAge.width)))

private theorem selectCell_eq (p : Ports n m bs cs) (ids : Nat) (slot : Fin 255) (k : BankCell bs cs → Nat → Plan m)
    (a : Nat) (f : Frame m) (cap : a≤min (cs-1) (2^32-1)) :
    eval (selectCell p ids slot k a) f=
      (cellAt p f (TapeInvocation.readWord f (getByte p (ids+slot.val))) a).bind (fun c =>
        eval (k c (TapeInvocation.readWord f (rowSize (c.row p).pin))) f) := by
  let id := TapeInvocation.readWord f (getByte p (ids+slot.val))
  rw [selectCell,cellAt,if_pos (by exact ⟨by omega,by exact_mod_cast cap⟩)]
  simp only [Int.toNat_natCast]
  by_cases within : a<cs
  · rw [dif_pos within,dif_pos within]
    change (if id≤bs-1 then eval (if h:id<bs then _ else TapeWalk.reject) f else none)=_
    by_cases valid : id<bs
    · rw [if_pos (by omega),dif_pos valid,dif_pos valid]
      let c : BankCell bs cs := ⟨⟨id,valid⟩,⟨a,within⟩⟩
      let present := f (p.state.pin (StoreFrame.bank c.bank cs).present)
      let live_ := f ((c.row p).pin live)
      let len := TapeInvocation.readWord f (rowSize (c.row p).pin)
      change (if present then (if live_ then (if len≤520 then eval (k c len) f else none) else none) else none)=
        (if present && live_ && decide (len≤520) then some c else none).bind _
      cases present <;> cases live_ <;> by_cases ok : len≤520 <;> simp [ok,len,c,id]
    · rw [dif_neg valid,dif_neg valid]
      split <;> rfl
  · rw [dif_neg within,dif_neg within];rfl

/-- A bank argument reads its signed delta from the wire, chooses the
actual live cell, charges its length, copies its complete register row
and advances the cursor. Its address calculation changes scratch alone. -/
theorem bankArgument (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (ids count off stopAt argc : Nat) (dst : Fin 15) (slot : Fin 255) (old value : Nat)
    (wire tail : List UInt8) (f : Frame m) (mode : TapeInvocation.readWord f (getByte p off)=slot.val+1)
    (valid : slot.val+1≤count) (parsed : ReleaseBatch.u32 wire=some (value,tail))
    (oldBound : old<2^32) (valBound : value<2^32) (field : wire.length-tail.length≤stopAt-(off+1))
    (room : stopAt-(off+1)≤wire.length)
    (data : ∀ j (ok : j<stopAt-(off+1)),octet f (getByte p (off+1+j))=wire[j]'(by omega))
    (stored : (cursorAge p.scratch slot).get f=fun i => old.testBit i.val)
    (apart : before p.source p.scratch) :
    ∃ g,(∀ j,(ageMath p).localPin j=none → g j=f j) ∧
      eval (argument p fee call ids count off stopAt dst.val argc) f=
        (cellAt p g (TapeInvocation.readWord g (getByte p (ids+slot.val))) (ReleaseBatch.nextAge old value)).bind
          (copyCell p fee call g slot dst argc (off+1+(wire.length-tail.length))) := by
  let w := wire.length-tail.length
  let cap := min (cs-1) (2^32-1)
  let space := deltaSpace p slot apart
  obtain ⟨g,ran,tested,same,keep⟩ := ageAddress p f slot (off+1) cap old value wire tail parsed
    (by dsimp [cap];omega) oldBound valBound stored (fun j h => data j (by omega))
    space.saved space.lower space.upper space.work space.result
  refine ⟨g,?_,?_⟩
  · intro j out;apply keep j <;> change (((ageMath p).localPin j).bind _).bind _=none <;> rw [out] <;> rfl
  rw [argument,dif_pos dst.isLt,TapeInvocation.selectWord _ _ _ _ _ mode valid,if_neg (by omega)]
  simp only [Nat.add_sub_cancel,dif_pos slot.isLt]
  rw [BatchDeltaWidth.select _ _ _ f wire tail value parsed valBound field room data]
  let action := copyPlan p fee call slot dst argc (off+1+w)
  change ((run (applyDelta p slot (off+1) w) f).bind (eval (.word (ageResult p.scratch).pin cap (selectCell p ids slot action))))=_
  rw [ran,Option.bind_some]
  let a := TapeInvocation.readWord g (ageResult p.scratch).pin
  by_cases within : a≤cap
  · have addr : (a:Int)=ReleaseBatch.nextAge old value := same within
    rw [TapeInvocation.selectWord _ _ _ _ _ rfl within,selectCell_eq _ _ _ _ _ _ within,←addr]
    cases found : cellAt p g (TapeInvocation.readWord g (getByte p (ids+slot.val))) a with
    | none => rfl
    | some c => exact copyPlan_eq p fee call slot dst argc (off+1+w) c g
  · have beyond : ¬(0≤ReleaseBatch.nextAge old value ∧ ReleaseBatch.nextAge old value≤(cap : Int)) := fun h => within (tested.mpr h)
    change (if a≤cap then _ else none)=_
    rw [if_neg within,cellAt,if_neg beyond];rfl

end RegScript.NanoBase.WalkBatch
