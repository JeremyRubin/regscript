import RegScript.NanoMeteredCall

set_option maxRecDepth 8192

namespace RegScript.NanoBase.MeteredCall
open OperandFrame ArithmeticCall ReleaseMachine CandidateProbe

private theorem high_pin (f : Frame (ArithmeticFrame.Size n nx ny)) (rows : Bytes × Option Bytes)
    (h : ValueALU.packet (bits (ArithmeticFrame.packet.get f)) = some rows) :
    f ArithmeticFrame.wide = rows.2.isSome := by
  rw [ArithmeticFrame.packet_fields] at h
  cases v : f ArithmeticFrame.valid <;> cases w : f ArithmeticFrame.wide <;> simp [v,w] at h
  all_goals cases h; rfl

private theorem high_kind (op sx sy : UInt8) (x y : Bytes) (rows : Bytes × Option Bytes)
    (h : ValueALU.reference op sx sy x y = some rows) : rows.2.isSome = decide (op=32) := by
  unfold ValueALU.reference at h
  cases a : ReleaseWords.numeric sx x with
  | none => simp [a] at h
  | some u =>
    cases b : ReleaseWords.numeric sy y with
    | none => simp [a,b] at h
    | some v =>
      simp only [a,b,bind,Option.bind_some,ValueALU.outcome_eq] at h
      split at h <;> cases h <;> rfl

private def applyRows (st : State) (enter : Bool) (a : Args)
    (v : Frame n × Nat × Nat × Option (Bytes × Option Bytes)) := do
  let t ← ArithmeticCharge.paid st enter v.2.1 v.2.2.1 (decide (a.op=32)).toNat
  ArithmeticFrame.writeResults a.dst.toNat a.upper.toNat v.2.2.2 t

private theorem ignored (st : State) (e : Bool) (x y w dst hi : Nat) :
    ((ArithmeticCharge.paid st e x y w).bind (ArithmeticFrame.writeResults dst hi none)) = none := by
  cases ArithmeticCharge.paid st e x y w <;> rfl

private theorem liftedNumber (a : Layout m n) (p : Fin 8 → Fin m) (f : Frame n) :
    number f (a.pin ∘ p) = number (a.get f) p := rfl

private theorem after_alu (bs cs : Nat) (st : State) (a : Args) (ord : Option Nat) (f : Frame (FrameSize bs cs))
    (enter : Bool) (t : State) (x y : Transfer (StoreFrame.size bs cs)) (short : 8≤bs)
    (result : ArithmeticFrame.observe f = ArithmeticFrame.outcome (args bs cs short) (grid bs cs st a ord) x y) :
    model enter bs cs t f = applyRows t enter a (ArithmeticFrame.observe f) := by
  let s := grid bs cs st a ord
  let p := args bs cs short
  have raw : ArithmeticFrame.state.get f=s := congrArg Prod.fst result
  have numberPin (i : Fin 16) : number f (atByte bs cs i) = (a.bytes i).toNat := by
    rw [atByte,liftedNumber,raw]; exact number_eq bs cs st a ord i
  have observed : ValueALU.packet (bits (ArithmeticFrame.packet.get f)) =
      ValueALU.reference (octet s p.op) (octet s p.left.selector) (octet s p.right.selector)
        (rowValue s x.1) (rowValue s y.1) := congrArg (fun v => v.2.2.2) result
  have opcode : octet s p.op = a.op := UInt8.toNat_inj.mp (number_eq bs cs st a ord 0)
  rw [opcode] at observed
  unfold model applyRows
  simp only [ArithmeticFrame.observe,numberPin]
  change (ArithmeticCharge.paid t enter _ _ _).bind
    (ArithmeticFrame.writeResults a.dst.toNat a.upper.toNat (ValueALU.packet (bits (ArithmeticFrame.packet.get f)))) = _
  cases rows : ValueALU.packet (bits (ArithmeticFrame.packet.get f)) with
  | none => exact (ignored ..).trans (ignored ..).symm
  | some v =>
    have kind := high_kind _ _ _ _ _ _ (observed.symm.trans rows)
    rw [(high_pin f v rows).trans kind]; rfl

private theorem gather (x : Option α) (obs : α → β) (k : α → Option γ) (finish : β → Option γ)
    (ok : ∀ u, x=some u → k u=finish (obs u)) : x.bind k = (x.map obs).bind finish := by
  cases x with
  | none => rfl
  | some u => exact ok u rfl

attribute [local irreducible] ValueALU.circuit selected rowValue ValueALU.reference
/-- Both reads, the optional dispatch and MUL tick, and both writes run
on the same bounded machine and are observed only at the end. -/
theorem evaluated (bs cs : Nat) (short : 8≤bs) (enter : Bool) (st : State)
    (a : Args) (ord : Option Nat) (tail : Bytes) (fit : StoreFrame.fits bs cs st) (bound : st.remaining < 2^32) :
    execute bs cs short enter st a ord tail =
      (ArithmeticFrame.result (args bs cs short) (grid bs cs st a ord)).bind
        (applyRows {st with code:=tail} enter a) := by
  rw [execute_eq _ _ _ _ _ _ _ _ fit bound]
  let p := args bs cs short
  let s := grid bs cs st a ord
  let init := initial bs cs st a ord
  let obs := ArithmeticFrame.observe (n:=StoreFrame.size bs cs) (nx:=extent) (ny:=extent)
  have valid := read_eq bs cs short st a ord
  change (run (ArithmeticFrame.body extent extent p) init).map obs = ArithmeticFrame.result p s at valid
  rw [←valid]
  apply gather
  intro u done_
  rw [done_,Option.map_some] at valid
  unfold ArithmeticFrame.result at valid
  cases inputs : ArithmeticFrame.inputs p s with
  | none => simp [inputs] at valid
  | some pair =>
    rcases pair with ⟨x,y⟩
    rw [inputs] at valid
    exact after_alu bs cs st a ord u enter _ x y short (Option.some.inj valid)

private theorem chargePrefix (st : State) (tail : Bytes) (x y work : Nat) :
    ArithmeticCharge.paid {st with code:=tail} false x y work =
      (debit work st).bind (fun q => pay {q.2 with code:=tail} x y) := by
  rw [ArithmeticCharge.paid_prefix]
  unfold debit
  split <;> rfl

private theorem commute (x : Option α) (y : Option β) (k : α → β → Option γ) :
    (x.bind fun a => y.bind (k a)) = y.bind fun b => x.bind fun a => k a b := by
  cases x <;> cases y <;> rfl

private theorem flatten (x : Option α) (k : α → Option β) (f : β → Option γ) :
    (x.bind k).bind f = x.bind (fun a => (k a).bind f) := by cases x <;> rfl

/-- An already-dispatched instruction charges MUL's prefix exactly once,
even if both destinations select the same register or stack. -/
theorem stage_eq (bs cs : Nat) (short : 8≤bs) (st : State)
    (a : Args) (ord : Option Nat) (tail : Bytes) (fit : StoreFrame.fits bs cs st)
    (bound : st.remaining < 2^32) (ordinal_ : ∀ o∈ord, o<2^64) (code : st.code = a.sx::a.sy::tail) :
    execute bs cs short false st a ord tail =
      (debit (decide (a.op=32)).toNat st).bind (fun q => Opcode.stage (effects ord) a.op a.dst.toNat a.upper.toNat q.2) := by
  rw [evaluated _ _ _ _ _ _ _ _ fit bound]
  let p := args bs cs short
  let s := grid bs cs st a ord
  let w := (decide (a.op=32)).toNat
  have stores : StoreHolds (StoreFrame.store bs cs) s st := StoreFrame.holds _ _ _ _ _ fit
  have od := StoreFrame.ordinal_eq bs cs st a.bytes ord ordinal_
  have left : Holds p.left s st ord := stores.reader _ short _ _ _ ord od
  have right : Holds p.right s st ord := stores.reader _ short _ _ _ ord od
  have cx : number s p.left.selector = a.sx.toNat := number_eq bs cs st a ord 1
  have cy : number s p.right.selector = a.sy.toNat := number_eq bs cs st a ord 2
  have op : octet s p.op = a.op := UInt8.toNat_inj.mp (number_eq bs cs st a ord 0)
  have sx : octet s p.left.selector = a.sx := UInt8.toNat_inj.mp cx
  have sy : octet s p.right.selector = a.sy := UInt8.toNat_inj.mp cy
  change (ArithmeticFrame.result p s).bind _ = (debit w st).bind _
  unfold ArithmeticFrame.result
  simp only [bind]
  rw [flatten]
  change ((ArithmeticFrame.inputs p s).bind (fun z =>
    (ArithmeticCharge.paid {st with code:=tail} false z.1.2.toNat z.2.2.toNat w).bind
      (ArithmeticFrame.writeResults _ _ (ValueALU.reference (octet s p.op) (octet s p.left.selector)
        (octet s p.right.selector) (rowValue s z.1.1) (rowValue s z.2.1))))) = _
  simp only [op,sx,sy,chargePrefix,flatten]
  rw [commute]
  cases up : debit w st with
  | none => rfl
  | some q =>
    obtain ⟨_,u⟩ := q
    have fields : u.code=st.code ∧ st.registers=u.registers ∧ st.banks=u.banks := by
      unfold debit at up
      split at up
      · cases up; exact ⟨rfl,rfl,rfl⟩
      · contradiction
    simp only [Option.bind_some]
    rw [window_eq p.left p.right s u ord a.op a.sx a.sy a.dst.toNat a.upper.toNat tail
      (fields.1.trans code) (left.sameStore fields.2.1 fields.2.2) (right.sameStore fields.2.1 fields.2.2) cx cy]
    unfold ArithmeticFrame.inputs afterReads
    cases x : selected p.left s <;> cases y : selected p.right s <;> simp only [bind,Option.bind_some,Option.bind_none,pure]
    rfl

end RegScript.NanoBase.MeteredCall
