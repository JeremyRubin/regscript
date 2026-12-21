import RegScript.Nano.Walk.Write
import RegScript.Nano.Walk.Fields
import RegScript.Nano.Signature.StreamProof

namespace RegScript.NanoBase.DigestOutput
open OperandFrame CandidateProbe ControlBranch

def wire (i : Fin Width) : Source 256 :=
  WalkFields.row 32 (fun b j => if h : 8*b+j<256 then .pin ⟨8*b+j,h⟩ else .literal false) i

def plan (state : Layout (StoreFrame.size bs cs) m) (slot : Layout 256 m) (row : Layout Width m) (stack : 0<bs)
    (dst : Nat) : Plan m :=
  (Plan.action (slot.load row wire (List.finRange Width))).seq (WalkValue.write state row stack dst)

/-- The complete result row carries exactly the 32 digest bytes in
message order, its ten-bit length and a live marker. -/
theorem encoded (slot : Layout 256 m) (f : Frame m) : (fun i => (wire i).read (slot.get f))=
    BankProgram.encodeValue 520 (SignatureStream.value f (SignatureStream.bytes slot)) := by
  let bs := SignatureStream.value f (SignatureStream.bytes slot)
  have len : bs.length=32 := by simp [bs,SignatureStream.value,SignatureStream.bytes]
  funext i
  by_cases marker : i.val=0
  · simp [wire,WalkFields.row,BankProgram.encodeValue,marker,show (SignatureStream.value f (SignatureStream.bytes slot)).length=32 from len,Source.read]
  by_cases head : i.val≤10
  · simp [wire,WalkFields.row,BankProgram.encodeValue,marker,head,show (SignatureStream.value f (SignatureStream.bytes slot)).length=32 from len,Source.read]
  let byte := (i.val-11)/8
  let bit := (i.val-11)%8
  have bitOK : bit<8 := Nat.mod_lt _ (by decide)
  change (wire i).read (slot.get f)=BankProgram.encodeValue 520 bs i
  simp only [wire,WalkFields.row,BankProgram.encodeValue,marker,head,if_false]
  by_cases yes : byte<32
  · have ix : byte<bs.length := by omega
    have index : 8*byte+bit<256 := by omega
    change (if byte<32 then (if h : 8*byte+bit<256 then Source.pin ⟨_,h⟩ else .literal false) else .literal false).read _=
      ((bs[byte]?).getD 0).toNat.testBit bit
    rw [if_pos yes,dif_pos index,List.getElem?_eq_getElem ix]
    simp only [Option.getD_some,bs,SignatureStream.value,SignatureStream.bytes,List.getElem_map,List.getElem_ofFn]
    exact (bits_at (fun j : Fin 8 => f (slot.pin ⟨8*byte+j.val,by have := j.isLt; omega⟩)) ⟨bit,bitOK⟩).symm
  · change (if byte<32 then _ else Source.literal false).read _=((bs[byte]?).getD 0).toNat.testBit bit
    rw [if_neg yes,List.getElem?_eq_none (by omega)]; simp [Source.read]

/-- The destination uses the same physical writer as every other walker
opcode. Its guard, register write or stack mutation is fully reflected
in the release outcome. -/
theorem plan_source (state : Layout (StoreFrame.size bs cs) m) (slot : Layout 256 m) (row : Layout Width m)
    (stack : 0<bs) (dst : Nat) (f : Frame m) (st : ReleaseMachine.State)
    (rep : StoreHolds (StoreFrame.store bs cs) (state.get f) st) (off : before slot row) (apart : before row state) :
    let d := SignatureStream.value f (SignatureStream.bytes slot)
    match ReleaseMachine.write dst d st with
    | none => eval (plan state slot row stack dst) f=none
    | some (_,next) => ∃ g,eval (plan state slot row stack dst) f=some g ∧
        StoreHolds (StoreFrame.store bs cs) (state.get g) next ∧
        ∀ j,row.localPin j=none → StoreFrame.unrelated ((StoreFrame.store bs cs).embed state) ⟨0,stack⟩ j → g j=f j := by
  let d := SignatureStream.value f (SignatureStream.bytes slot)
  have len : d.length=32 := by simp [d,SignatureStream.value,SignatureStream.bytes]
  let mid := row.put f (BankProgram.encodeValue 520 d)
  have moved : run (slot.load row wire (List.finRange Width)) f=some mid := by
    rw [Layout.load_all _ _ off,encoded]
  have v : valueOf row mid=d := by
    simp only [valueOf,mid,Layout.get_put]; exact BankProgram.decode_encode _ _ (by omega) (by omega)
  have same : state.get mid=state.get f := by
    funext i; simp [mid,Layout.get,Layout.put,before_symm _ _ apart i]
  have step := WalkValue.write_source state row stack dst mid st (same.symm ▸ rep) apart (by rw [v]; omega)
  rw [v] at step
  change (match ReleaseMachine.write dst d st with | none => _ | some (_,_) => _) 
  cases h : ReleaseMachine.write dst d st with
  | none =>
    rw [h] at step
    change (run (slot.load row wire (List.finRange Width)) f).bind _=none
    rw [moved,Option.bind_some]; exact step
  | some q =>
    obtain ⟨u,next⟩ := q; cases u
    rw [h] at step
    obtain ⟨g,ran,data,keep⟩ := step
    refine ⟨g,?_,data,?_⟩
    · change (run (slot.load row wire (List.finRange Width)) f).bind _=some g
      rw [moved,Option.bind_some]; exact ran
    · intro j scratch safe; rw [keep j safe]; simp [mid,Layout.put,scratch]

end RegScript.NanoBase.DigestOutput
