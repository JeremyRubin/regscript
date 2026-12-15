import RegScript.NanoArithmeticCall

set_option maxRecDepth 8192

namespace RegScript.NanoBase.ArithmeticCall
open ReleaseMachine OperandFrame CandidateProbe
private def snapshotVector (w : WriteInputs frame cells) (f : Frame frame) (st : State) : State :=
  let slots := Vector.ofFn (fun i => valueOf (w.register i) f)
  {st with registers := slots.get, banks := st.banks.modifyHead (fun b => {b with values := stackValues w f})}

@[csimp] private theorem snapshot_vector : @snapshot = @snapshotVector := by
  funext frame cells w f st
  unfold snapshot snapshotVector
  congr 1
  funext i
  simp [Vector.get]
  rfl

private abbrev WriteFrame (n : Nat) := n+Width

private def base (n : Nat) : Layout n (WriteFrame n) := .slice 0 (by unfold WriteFrame; omega)
private def output (n : Nat) : Layout Width (WriteFrame n) := .slice n (by unfold WriteFrame; omega)

private def one (bs cs : Nat) (stack : 0<bs) (st : State) (dst : Nat) (v : Bytes) : Option (Unit × State) :=
  if StoreFrame.fits bs cs st ∧ v.length≤520 ∧ dst<256 then
    let n := StoreFrame.size bs cs
    let ops := fun _ : Fin 16 => dst.toUInt8
    let s := StoreFrame.encode bs cs st ops none
    let f := (output n).put ((base n).put (fun _ => false) s) (BankProgram.encodeValue 520 v)
    let target := (base n).pin ∘ StoreFrame.instructionByte bs cs 3
    let w := ((StoreFrame.store bs cs).embed (base n)).writer stack (output n) target
    (evalWrite w f).map (fun g => ((),snapshot w g st))
  else ReleaseMachine.write dst v st

private theorem one_eq (bs cs : Nat) (stack : 0<bs) (st : State) (dst : Nat) (v : Bytes) :
    one bs cs stack st dst v = ReleaseMachine.write dst v st := by
  unfold one; split
  · rename_i ok; obtain ⟨fit,len,bound⟩ := ok
    let n := StoreFrame.size bs cs
    let ops := fun _ : Fin 16 => dst.toUInt8
    let s := StoreFrame.encode bs cs st ops none
    let f := (output n).put ((base n).put (fun _ => false) s) (BankProgram.encodeValue 520 v)
    let target := (base n).pin ∘ StoreFrame.instructionByte bs cs 3
    let w := ((StoreFrame.store bs cs).embed (base n)).writer stack (output n) target
    have off : before (output n) (base n) := by intro i; simp [output,base,Layout.slice]
    have apart : WriteApart w := StoreFrame.writer_apart bs cs stack (base n) (output n) off target
    have original : (base n).get f = s := by
      funext i
      change ((output n).put ((base n).put (fun _ => false) s) (BankProgram.encodeValue 520 v)) ((base n).pin i) = s i
      rw [Layout.put,(before_symm _ _ off) i]
      exact congrFun (Layout.get_put (base n) (fun _ => false) s) i
    have live : StoreHolds (StoreFrame.store bs cs) ((base n).get f) st := original.symm ▸ StoreFrame.holds bs cs st ops none fit
    have rep : WriteHolds w f st := (live.embed (base n) f).writer _ stack (output n) target
    have wire : number f w.dst = dst := by
      have same {k m : Nat} (w : Layout k m) (g : Frame m) (p : BytePins k) : number g (w.pin ∘ p)=number (w.get g) p := rfl
      change number f ((base n).pin ∘ StoreFrame.instructionByte bs cs 3) = dst
      rw [same,original,StoreFrame.instruction_eq]; exact UInt8.toNat_ofNat_of_lt' bound
    have value : valueOf w.value f=v := by
      change BankProgram.decodeRow 520 ((output n).get ((output n).put _ _))=v
      rw [Layout.get_put,BankProgram.decode_encode _ _ len len]
    change (evalWrite w f).map _ = _
    rw [←evalWrite_eq w f apart.valueReg apart.slots,write_release w f st dst apart rep wire,value]
  · rfl

/-- Packed publication needs the stored rows and one temporary result row.
Arithmetic scratch has already been consumed when these writes run. -/
private def publishRows (bs cs : Nat) (stack : 0<bs) (a : Args) (st : State)
    (rows : Option (Bytes × Option Bytes)) : Option (Unit × State) := do
  let (v,h) ← rows
  let t ← match h with
    | some y => (one bs cs stack st a.upper.toNat y).map Prod.snd
    | none => some st
  one bs cs stack t a.dst.toNat v

private theorem publishRows_eq (bs cs : Nat) (stack : 0<bs) (a : Args) (st : State)
    (rows : Option (Bytes × Option Bytes)) :
    publishRows bs cs stack a st rows = ArithmeticFrame.writeResults a.dst.toNat a.upper.toNat rows st := by
  cases rows with
  | none => rfl
  | some pair =>
    obtain ⟨v,h⟩ := pair
    cases h with
    | none => exact one_eq ..
    | some y =>
      unfold publishRows
      dsimp only [bind,Option.bind_some]
      rw [one_eq]
      change _ = (ReleaseMachine.write a.upper.toNat y st).bind (fun t => ReleaseMachine.write a.dst.toNat v t.2)
      cases ReleaseMachine.write a.upper.toNat y st with
      | none => rfl
      | some t => exact one_eq ..

/-- Both operand routes see the original frame. The native evaluator
applies the ALU result rows in their physical publication order. -/
def packed (bs cs : Nat) (short : 8≤bs) (st : State) (a : Args) (ord : Option Nat) (tail : Bytes) : Option (Unit × State) := do
  let p := args bs cs short
  let s := grid bs cs st a ord
  let x ← selected p.left s
  let y ← selected p.right s
  let t ← pay {st with code:=tail} x.2.toNat y.2.toNat
  publishRows bs cs (by omega) a t (ValueALU.operate a.op a.sx a.sy (rowValue s x.1) (rowValue s y.1))

attribute [local irreducible] selected rowValue ValueALU.reference

theorem packed_eq (bs cs : Nat) (short : 8≤bs) (st : State) (a : Args) (ord : Option Nat) (tail : Bytes)
    (fit : StoreFrame.fits bs cs st) (bounded : ∀ o∈ord, o<2^64) (code : st.code=a.sx::a.sy::tail) :
    packed bs cs short st a ord tail = Opcode.stage (effects ord) a.op a.dst.toNat a.upper.toNat st := by
  let p := args bs cs short
  let s := grid bs cs st a ord
  have store : StoreHolds (StoreFrame.store bs cs) s st := StoreFrame.holds _ _ _ _ _ fit
  have ordinal_ := StoreFrame.ordinal_eq bs cs st a.bytes ord bounded
  have left : Holds p.left s st ord := store.reader _ short _ _ _ ord ordinal_
  have right : Holds p.right s st ord := store.reader _ short _ _ _ ord ordinal_
  have cx : number s p.left.selector = a.sx.toNat := number_eq bs cs st a ord 1
  have cy : number s p.right.selector = a.sy.toNat := number_eq bs cs st a ord 2
  rw [window_eq p.left p.right s st ord a.op a.sx a.sy a.dst.toNat a.upper.toNat tail code left right cx cy]
  unfold packed afterReads
  rw [ValueALU.operate_eq]
  dsimp only [p,s] at *
  cases hx : selected (args bs cs short).left (grid bs cs st a ord) with
  | none => simp only [bind,Option.bind_none]
  | some x =>
    cases hy : selected (args bs cs short).right (grid bs cs st a ord) with
    | none => simp only [bind,Option.bind_none,Option.bind_some]
    | some y =>
      simp only [bind,Option.bind_some]
      cases hd : pay {st with code:=tail} x.2.toNat y.2.toNat with
      | none => rfl
      | some t =>
        exact publishRows_eq bs cs (by omega) a t _

end RegScript.NanoBase.ArithmeticCall
