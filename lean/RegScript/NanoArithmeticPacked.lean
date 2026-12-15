import RegScript.NanoArithmeticCall

set_option maxRecDepth 8192

namespace RegScript.NanoBase.ArithmeticCall
open ReleaseMachine OperandFrame CandidateProbe
open ArithmeticFrame (state low high packet wide valid)

attribute [local irreducible] ValueALU.circuit

private def tagged (upper : Option Bytes) : Frame (ArithmeticFrame.Size n nx ny) := fun i =>
  decide (i=valid) || (upper.isSome && decide (i=wide))

private def payload (s : Frame n) (v : Bytes) (h : Option Bytes) : Frame (ArithmeticFrame.Size n nx ny) :=
  low.put (high.put (state.put (tagged h) s) (BankProgram.encodeValue 520 (h.getD []))) (BankProgram.encodeValue 520 v)

private theorem separate (a : Layout m frame) (b : Layout k frame) (off : before a b)
    (f : Frame frame) (v : Frame k) : a.get (b.put f v) = a.get f := by
  funext i; simp [Layout.get,Layout.put,off i]

private theorem slices {a b m k frame : Nat} {ha : a+m≤frame} {hb : b+k≤frame}
    (sep : a+m≤b ∨ b+k≤a) : before (Layout.slice a ha) (Layout.slice b hb) := by
  intro i; have := i.isLt; simp [Layout.slice]; omega

private theorem payload_state (s : Frame n) (v : Bytes) (h : Option Bytes) :
    (state (nx:=nx) (ny:=ny)).get (payload s v h) = s := by
  rw [payload,separate state low (slices (Or.inl (by unfold ArithmeticFrame.Args; omega))),
    separate state high (slices (Or.inl (by unfold ArithmeticFrame.Args; omega))),Layout.get_put]

private theorem payload_packet (s : Frame n) (v : Bytes) (h : Option Bytes)
    (vFit : v.length≤520) (hFit : (h.getD []).length≤520) :
    ValueALU.packet (bits ((packet (nx:=nx) (ny:=ny)).get (payload s v h))) = some (v,h) := by
  let f := payload (nx:=nx) (ny:=ny) s v h
  have lo : valueOf low f = v := by
    unfold valueOf f payload; rw [Layout.get_put,BankProgram.decode_encode _ _ vFit vFit]
  have hi : valueOf high f = h.getD [] := by
    unfold valueOf f payload
    rw [separate high low (slices (Or.inr (by omega))),Layout.get_put,BankProgram.decode_encode _ _ hFit hFit]
  have rest (j : Fin (ArithmeticFrame.Size n nx ny)) (later : ArithmeticFrame.Args n+Width+Width ≤ j.val) :
      f j = tagged h j := by
    have loOff : (low (n:=n) (nx:=nx) (ny:=ny)).localPin j=none := by simp [low,Layout.slice]; omega
    have hiOff : (high (n:=n) (nx:=nx) (ny:=ny)).localPin j=none := by simp [high,Layout.slice]; omega
    have stOff : (state (n:=n) (nx:=nx) (ny:=ny)).localPin j=none := by simp [state,Layout.slice]; unfold ArithmeticFrame.Args at later; omega
    simp only [f,payload,Layout.put,loOff,hiOff,stOff]
  have isValid : f valid = true := by
    rw [rest _ (by simp [valid,packet,Layout.slice];omega)]; simp [tagged]
  have isWide : f wide=h.isSome := by
    have different : (wide (n:=n) (nx:=nx) (ny:=ny))≠valid := by
      intro e; have := congrArg Fin.val e; simp [wide,valid,packet,Layout.slice] at this
    rw [rest _ (by simp [wide,packet,Layout.slice,Nat.add_assoc])]; simp [tagged,different]
  change ValueALU.packet (bits (packet.get f))=_
  rw [ArithmeticFrame.packet_fields,isValid,if_pos rfl,lo,isWide]
  cases h <;> simp_all

/-- Packed execution only constructs the reached destination transfer. -/
private def commitPacked (bs cs : Nat) (stack : 0<bs) (st : State) (f : Frame (FrameSize bs cs)) :=
  let s := machine bs cs
  let l := s.writer stack low (atByte bs cs 3)
  let h := s.writer stack high (atByte bs cs 4)
  if f valid then
    ((if f wide then evalWrite h f else some f).bind (evalWrite l)).map (fun g => ((),snapshot l g st))
  else none

@[csimp] private theorem packed_commit : commitRows = commitPacked := by
  funext bs cs stack st f
  dsimp only [commitRows,commitPacked]
  rw [ArithmeticFrame.publish_eq (machine bs cs) stack (atByte bs cs 3) (atByte bs cs 4) f (lower_apart bs cs stack) (upper_apart bs cs stack)]
  split <;> rfl

private def publishRows (bs cs : Nat) (short : 0<bs) (s : Frame (StoreFrame.size bs cs))
    (a : Args) (st : State) (rows : Option (Bytes × Option Bytes)) : Option (Unit × State) := do
  let (v,h) ← rows
  if v.length ≤ 520 ∧ (h.getD []).length ≤ 520 then
    commitRows bs cs short st (payload s v h)
  else ArithmeticFrame.writeResults a.dst.toNat a.upper.toNat rows st

private theorem publishRows_eq (bs cs : Nat) (short : 0<bs) (s : Frame (StoreFrame.size bs cs))
    (a : Args) (st : State) (rows : Option (Bytes × Option Bytes))
    (rep : StoreHolds (StoreFrame.store bs cs) s st)
    (pins : ∀ i : Fin 16, number s (StoreFrame.instructionByte bs cs i)=(a.bytes i).toNat) :
    publishRows bs cs short s a st rows = ArithmeticFrame.writeResults a.dst.toNat a.upper.toNat rows st := by
  cases rows with
  | none => rfl
  | some result =>
    obtain ⟨v,h⟩ := result
    by_cases fit : v.length≤520 ∧ (h.getD []).length≤520
    · simp only [publishRows,bind,Option.bind_some,fit]
      let f : Frame (FrameSize bs cs) := payload s v h
      have original : ArithmeticFrame.state.get f = s := payload_state ..
      have good : StoreHolds (StoreFrame.store bs cs) (ArithmeticFrame.state.get f) st := original.symm ▸ rep
      have holds : StoreHolds (machine bs cs) f st := good.embed ArithmeticFrame.state _
      have address (i : Fin 16) : number f (atByte bs cs i) = (a.bytes i).toNat := by
        have same {k m : Nat} (w : Layout k m) (g : Frame m) (p : BytePins k) : number g (w.pin ∘ p)=number (w.get g) p := rfl
        rw [atByte,same,original,pins]
      change commitRows bs cs short st f=_
      rw [commitRows_eq _ _ _ _ f holds,address,address,payload_packet _ _ _ fit.1 fit.2]
      rfl
    · simp [publishRows,fit,bind]

/-- Both operand routes see the original frame. The native evaluator
populates the same ALU packet and applies its two writes in order. -/
def packed (bs cs : Nat) (short : 8≤bs) (st : State) (a : Args) (ord : Option Nat) (tail : Bytes) : Option (Unit × State) := do
  let p := args bs cs short
  let s := grid bs cs st a ord
  let x ← selected p.left s
  let y ← selected p.right s
  let t ← pay {st with code:=tail} x.2.toNat y.2.toNat
  publishRows bs cs (by omega) s a t (ValueALU.operate a.op a.sx a.sy (rowValue s x.1) (rowValue s y.1))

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
        obtain ⟨regs,banks⟩ := pay_sameStore _ _ _ _ hd
        have live : StoreHolds (StoreFrame.store bs cs) s t := preservedStore store t regs banks
        exact publishRows_eq _ _ _ _ _ t _ live (number_eq bs cs st a ord)

end RegScript.NanoBase.ArithmeticCall
