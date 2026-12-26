import ExecPolicyCurveExplicitCode

/-! rs_take consumes exactly the six fields. Its data pointer starts
  one byte after the descriptor's width. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc policy take fuel p len table target user : Nat}
  {work : Work} {width : UInt8} {fields rest : Bytes}

def fieldRAM (v : Registers) (m : RAM) (p len : Nat) (fields rest : Bytes) :=
  Take.after m (v 11) (base v+16) p (len-(fields++rest).length) fields.length (fields++rest).length

theorem fieldRAM.keep (stack : Stack domain v pc) :
    Pair.Scratch v (fieldRAM v m p len fields rest) m := by
  have := stack.top
  exact fun _ area pos => Take.outside _ _ _ _ _ _ _ _ pos (.inr (by omega))

theorem fieldRAM.reader (stack : Stack domain v pc)
    (input : OperandReader (v 11) p len m (fields++rest))
    (above : v 2 ≤ v 11) (apart : p+len ≤ base v ∨ v 2 ≤ p) :
    OperandReader (v 11) p len (fieldRAM v m p len fields rest) rest := by
  have := stack.top
  have enough : fields.length ≤ (fields++rest).length := by simp
  have here : OperandReader (v 11) p len
      (Take.output m (base v+16) p (len-(fields++rest).length) fields.length) (fields++rest) := by
    refine input.keep ?_
    intro i area
    rw [Take.output, if_neg (by omega), store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega)]
  have read := here.skip enough
  rw [List.drop_left] at read
  rw [fieldRAM, Take.after, if_pos enough]
  exact read

private theorem fieldCount (n : Nat) (small : n ≤ 66) :
    rv.minus (rv.left n 3) (rv.left n 1) = 6*n := by
  simp only [rv, sub, slli, Nat.shiftLeft_eq]
  omega

private theorem ExplicitCode.enter (code : ExplicitCode (loadLinked text 0) policy take)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+372) w m) :
    Link.AtPC text domain s (fuel+7) take (put (takeArgs rv w) 1 (address (policy+379))) m := by
  have setup := code.setup rv w
  rw [Replay.direct_call code.call] at setup
  exact hit.then_tail image (by decide) setup

private theorem Live.args (live : Live domain v w pc m) (policy : Nat) :
    Live domain v (put (takeArgs rv w) 1 (address (policy+379))) pc m := by
  refine ⟨?_, live.machine, live.reader⟩
  unfold takeArgs
  iterate 6 refine Frame.put ?_ _ _ (by decide)
  exact live.toFrame

private theorem ExplicitCode.invoke (code : ExplicitCode (loadLinked text 0) policy take)
    (leaf : Link.Leaf text take rsTakeBytes) (call : Link.AtPC text domain s fuel take t m)
    (frame : Live domain v t pc m) (link : t 1 = address (policy+379))
    (rd : t 10 = v 11) (amount : t 11 = fields.length) (dst : t 12 = base v+16)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11)
    (input : OperandReader (v 11) p len m (fields++rest)) :
    let z := fieldRAM v m p len fields rest
    ∃ n u, Live domain v u pc z ∧ u 9 = t 9 ∧ Link.AtPC text domain s n (policy+380) u z := by
  obtain ⟨_, steps, entry, ram⟩ := call
  have := frame.stack.top
  have := frame.stack.fits 2
  have total := Nat.sub_add_cancel input.remaining
  obtain ⟨u, kept, ok, cpu, run, tail⟩ := verifier_take (r := t) (pc := policy+379) (data := p)
    leaf entry ram link (by rw [rd]; exact input.room) (by omega)
    (show len-(fields++rest).length+(fields++rest).length < 2^64 by rw [total]; exact input.fits)
    (.inr (.inl (by omega))) (by rw [rd]; exact header) (by rw [rd]; exact input.data)
    (by rw [rd, total]; exact input.size) (by rw [rd]; exact input.pos)
  rw [amount, if_pos (by simp)] at ok
  rw [rd, dst, amount] at tail
  have after : Link.AtPC text domain s (fuel+18) (policy+379) u (fieldRAM v m p len fields rest) :=
    ⟨cpu, steps.append run, tail⟩
  have checked := code.status u
  rw [if_neg (by omega)] at checked
  refine ⟨_, u, frame.keep kept ?_, kept 9 rfl, after.then_tail leaf.toImage (by decide) checked⟩
  exact fun i lo hi => Take.outside _ _ _ _ _ _ _ _ (by omega) (.inr (by omega))

private theorem takeArgs.regs (op : Alu) (w : Registers) (policy : Nat) :
    let t := put (takeArgs op w) 1 (address (policy+379))
    t 10 = op.plus (w 19) 0 ∧ t 11 = op.minus (op.left (w 10) 3) (op.left (w 10) 1) ∧
    t 12 = op.plus (w 2) 16 := ⟨rfl, rfl, rfl⟩

private theorem Live.argValues (live : Live domain v w pc m)
    (size : w 10 = width.toNat) (small : width.toNat ≤ 66) (count : fields.length = 6*width.toNat)
    (policy : Nat) :
    let t := put (takeArgs rv w) 1 (address (policy+379))
    t 10 = v 11 ∧ t 11 = fields.length ∧ t 12 = base v+16 := by
  have := live.stack.top
  have := live.stack.fits 2
  obtain ⟨rd, amount, dst⟩ := takeArgs.regs rv w policy
  rw [live.sp] at dst
  rw [live.reader] at rd
  rw [size, fieldCount _ small, ← count] at amount
  exact ⟨rd.trans (Nat.mod_eq_of_lt (live.stack.fits 11)), amount,
    dst.trans (Nat.mod_eq_of_lt (by omega))⟩

theorem ExplicitCode.consume (code : ExplicitCode (loadLinked text 0) policy take)
    (leaf : Link.Leaf text take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (policy+372) w m) (live : Live domain v w pc m)
    (size : w 10 = width.toNat) (small : width.toNat ≤ 66) (count : fields.length = 6*width.toNat)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11)
    (input : OperandReader (v 11) p len m (fields++rest)) :
    let z := fieldRAM v m p len fields rest
    ∃ n t, Live domain v t pc z ∧ t 9 = w 9 ∧ Link.AtPC text domain s n (policy+380) t z := by
  let t := put (takeArgs rv w) 1 (address (policy+379))
  obtain ⟨rd, amount, dst⟩ := live.argValues size small count policy
  exact code.invoke (t := t) leaf (code.enter leaf.toImage hit) (live.args policy) rfl rd amount dst
    header above input

theorem ExplicitCode.checkHead (code : ExplicitCode (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+380) w m) (live : Live domain v w pc m)
    (ptr : readLE m 8 (base v+16) = p)
    (data : SourceOp.Borrow domain m p fields) (positive : 0 < fields.length) :
    if fields.head? = some 0 then Answer text domain s v pc m false
    else ∃ t, Live domain v t pc m ∧ t 9 = w 9 ∧
      Link.AtPC text domain s (fuel+3) (policy+383) t m := by
  cases fields with
  | nil => simp at positive
  | cons b bs =>
    have := live.stack.top
    have := live.stack.fits 2
    have := data.room
    let t := put (put w 10 p) 10 b.toNat
    have step : Link.AtPC text domain s (fuel+3)
        (if b.toNat = 0 then policy+855 else policy+383) t m := by
      apply hit.then_segment image (by decide)
      rw [code.leading, live.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) ptr ?_
      rw [show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => data.mapped i lo (by omega)) (data.bytes 0 b rfl) ?_
      dsimp only
      split <;> exact Link.Reaches.tail _ _ _ _
    have held : Live domain v t pc m :=
      live.keep (Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)) (fun _ _ _ => rfl)
    simp only [List.head?_cons, Option.some.injEq]
    split
    · rename_i zero
      rw [if_pos (by rw [zero]; rfl)] at step
      exact held.toFrame.answer layout image step (show b.toNat = 0 by rw [zero]; rfl)
    rename_i nz
    rw [if_neg (show b.toNat ≠ 0 from fun h => nz (UInt8.toNat_inj.mp h))] at step
    exact ⟨t, held, rfl, step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve
