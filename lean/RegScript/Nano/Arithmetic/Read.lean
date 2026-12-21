import RegScript.Nano.Arithmetic.Frame

set_option maxRecDepth 8192

namespace RegScript.NanoBase.ArithmeticFrame
open OperandFrame CandidateProbe

private theorem earlier (a : Layout m frame) (b : Layout k frame) (off : before a b)
    (f : Frame frame) (v : Frame k) : a.get (b.put f v) = a.get f := by
  funext i; simp [Layout.get,Layout.put,off i]

private theorem slices {a b m k frame : Nat} {ha : a+m≤frame} {hb : b+k≤frame}
    (sep : a+m≤b) : before (Layout.slice a ha) (Layout.slice b hb) := by
  intro i; have := i.isLt; simp [Layout.slice]; omega

private def saved (f : Frame (Size n nx ny)) (x y : Transfer n) :=
  second.put (first.put f (materialize (state.get f) x)) (materialize (state.get f) y)

private theorem saved_state (f : Frame (Size n nx ny)) (x y : Transfer n) :
    state.get (saved f x y) = state.get f := by
  unfold saved
  rw [earlier state second (slices (by omega)),earlier state first (slices (by omega))]

private theorem saved_first (f : Frame (Size n nx ny)) (x y : Transfer n) :
    first.get (saved f x y) = materialize (state.get f) x := by
  rw [saved,earlier first second (slices (by omega)),Layout.get_put]

private theorem saved_second (f : Frame (Size n nx ny)) (x y : Transfer n) :
    second.get (saved f x y) = materialize (state.get f) y := Layout.get_put ..

private theorem row_materialized (s : Frame n) (x : Transfer n) :
    ValueProgram.read (bits fun i : Fin Width => materialize s x ⟨i.val,by have := i.isLt; unfold TransferWidth; omega⟩)
      = rowValue s x.1 := by
  rw [transfer_row]; exact ValueProgram.read_frame _

private theorem read_left (p : Inputs n cells) (f : Frame (Size n nx ny)) (x y : Transfer n) :
    row (args.get (saved f x y)) (pins p).x = rowValue (state.get f) x.1 := by
  have eq (i : Fin Width) : args.get (saved f x y) ((pins p).x i) =
      first.get (saved f x y) ⟨i.val,by have := i.isLt; unfold TransferWidth; omega⟩ := by
    simp [args,first,Layout.get,Layout.slice,pins]
  unfold row; simp only [eq,saved_first,row_materialized]

private theorem read_right (p : Inputs n cells) (f : Frame (Size n nx ny)) (x y : Transfer n) :
    row (args.get (saved f x y)) (pins p).y = rowValue (state.get f) y.1 := by
  have eq (i : Fin Width) : args.get (saved f x y) ((pins p).y i) =
      second.get (saved f x y) ⟨i.val,by have := i.isLt; unfold TransferWidth; omega⟩ := by
    simp [args,second,Layout.get,Layout.slice,pins]
  unfold row; simp only [eq,saved_second,row_materialized]

private theorem charge_at (a : Layout TransferWidth frame) (f : Frame frame) (s : Frame n) (q : Transfer n)
    (h : a.get f = materialize s q) : cost a f = q.2.toNat := by
  apply number_of _ _ _ q.2.toNat_lt
  intro i
  exact (congrFun h ⟨Width+i.val,by have := i.isLt; unfold TransferWidth; omega⟩).trans (transfer_charge s q i)

private theorem unchanged (a : Layout k (Size n nx ny)) (f g : Frame (Size n nx ny))
    (ap : before a packet) (aw : before a scratch)
    (rest : ∀ j, packet.localPin j = none → scratch.localPin j = none → g j = f j) :
    a.get g = a.get f := funext fun i => rest _ (ap i) (aw i)

attribute [local irreducible] ValueALU.circuit compute selected materialize rowValue ValueALU.reference CandidateProbe.bits

private theorem after_sources (p : Inputs n cells) (f : Frame (Size n nx ny)) (x y : Transfer n)
    (hx : ValueNumber.Sufficient nx (octet (state.get f) p.left.selector) (rowValue (state.get f) x.1))
    (hy : ValueNumber.Sufficient ny (octet (state.get f) p.right.selector) (rowValue (state.get f) y.1)) :
    (run (compute nx ny (pins p) args scratch packet) (saved f x y)).map observe =
      some (outcome p (state.get f) x y) := by
  let t := saved f x y
  have left := read_left p f x y
  have right := read_right p f x y
  have same := saved_state f x y
  have instruction (wire : BytePins n) : octet (args.get t) (liftPin ∘ wire) = octet (state.get f) wire := by
    change octet (state.get t) wire = _; rw [same]
  obtain ⟨g,ran,value,rest⟩ := compute_eq nx ny (pins p) args scratch packet t
    (by rw [left]; change ValueNumber.Sufficient nx (octet (args.get t) (liftPin ∘ p.left.selector)) _; rw [instruction];exact hx)
    (by rw [right];change ValueNumber.Sufficient ny (octet (args.get t) (liftPin ∘ p.right.selector)) _;rw [instruction];exact hy) (slices (by omega)) (by
      intro i; simp [packet,scratch,Layout.slice])
  rw [left,right] at value
  simp only [pins,instruction] at value
  have live := (unchanged state t g (slices (by unfold Args; omega)) (slices (by unfold Args; omega)) rest).trans same
  have cx := charge_at first g _ x ((unchanged first t g (slices (by unfold Args; omega))
    (slices (by unfold Args; omega)) rest).trans (saved_first f x y))
  have cy := charge_at second g _ y ((unchanged second t g (slices (by unfold Args; omega))
    (slices (by unfold Args; omega)) rest).trans (saved_second f x y))
  rw [ran,Option.map_some]
  exact congrArg some (by simp only [observe,outcome,live,cx,cy,value])

private theorem map_reads (l : Option α) (r : Option β) (save : α → β → γ) (go : γ → Option δ)
    (observe : δ → ε) (out : α → β → ε)
    (h : ∀ x y, l=some x → r=some y → (go (save x y)).map observe = some (out x y)) :
    (((do let x ← l; let y ← r; return save x y).bind go).map observe) =
      (do let (x,y) ← (do let x ← l; let y ← r; return (x,y)); return out x y) := by
  cases l with
  | none => rfl
  | some x =>
    cases r with
    | none => rfl
    | some y => exact h x y rfl rfl

theorem body_eq (p : Inputs n cells) (f : Frame (Size n nx ny))
    (hx : ∀ x, selected p.left (state.get f) = some x → ValueNumber.Sufficient nx (octet (state.get f) p.left.selector) (rowValue (state.get f) x.1))
    (hy : ∀ y, selected p.right (state.get f) = some y → ValueNumber.Sufficient ny (octet (state.get f) p.right.selector) (rowValue (state.get f) y.1)) :
    (run (body nx ny p) f).map observe = result p (state.get f) := by
  rw [body,run,pair_eq p.left p.right state first second f (slices (by omega)) (slices (by omega))]
  exact map_reads (selected p.left (state.get f)) (selected p.right (state.get f))
    (saved f) (run (compute nx ny (pins p) args scratch packet)) observe (outcome p (state.get f))
    (fun x y hl hr => after_sources p f x y (hx x hl) (hy y hr))

theorem body_live (p : Inputs n cells) (f g : Frame (Size n nx ny)) (ran : run (body nx ny p) f=some g) :
    ValueALU.livePacket (CandidateProbe.bits (packet.get g)) := by
  rw [body,run] at ran
  obtain ⟨v,_,computed⟩ := Option.bind_eq_some_iff.mp ran
  apply compute_live nx ny (pins p) args scratch packet v g _ _ computed
  · apply slices;omega
  · intro i; simp [scratch,packet,Layout.slice]

end RegScript.NanoBase.ArithmeticFrame
