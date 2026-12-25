import PolicyConstCharge

/-! rs_take returns the pointer at the current program position and
  advances the cursor by exactly the literal length. Both outputs are
  disjoint from the borrowed payload, including an empty suffix. -/
namespace RegScript.RV64.SailProof.PolicyOp.Const

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {text bytes : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy compact take fuel addr p len : Nat} {xs rest : List UInt8}

def payload (p len : Nat) (xs rest : List UInt8) := p + (len - (xs++rest).length)

def span (v : Registers) (m : RAM) (p len : Nat) (xs rest : List UInt8) :=
  storeLE (storeLE (storeLE m 8 (base v+24) xs.length) 8 (base v+16) (payload p len xs rest))
    8 (v 11+16) (len-rest.length)

theorem span.keep {k : Nat}
    (away : k < base v+16 ∨ base v+32 ≤ k) (pos : k < v 11+16 ∨ v 11+24 ≤ k) :
    span v m p len xs rest k = m k := by
  unfold span
  rw [store_outside _ _ _ _ _ pos, store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]

theorem span.position (bound : len < 2^64) :
    readLE (span v m p len xs rest) 8 (v 11+16) = len-rest.length :=
  read_store _ _ _ _ (by omega)

private theorem output (input : OperandReader (v 11) p len m (xs++rest))
    (nonnull : p ≠ 0) (room : p+len < 2^64) :
    Take.after m (v 11) (base v+16) p (len-(xs++rest).length) xs.length (xs++rest).length =
      span v m p len xs rest := by
  have := input.remaining
  simp only [List.length_append] at this
  unfold Take.after Take.output RVReader.borrowed span payload
  rw [if_pos (by simp), if_neg (by omega), if_neg nonnull, Nat.mod_eq_of_lt (by omega),
    show len-(xs++rest).length+xs.length = len-rest.length by rw [List.length_append]; omega]

theorem span.borrow (input : OperandReader (v 11) p len m (xs++rest))
    (stack : Stack domain v pc) (wire : Mapped domain len p) (room : p+len < 2^64)
    (apart : p+len ≤ base v ∨ v 2 ≤ p) :
    SourceOp.Borrow domain (span v m p len xs rest) (payload p len xs rest) xs := by
  have := input.remaining
  have := input.separate
  have := stack.top
  simp only [List.length_append] at *
  refine ⟨by unfold payload; rw [List.length_append]; omega, ?_, ?_⟩
  · unfold payload
    rw [List.length_append]
    exact fun k lo hi => wire k (by omega) (by omega)
  intro i b found
  have live := (List.getElem?_eq_some_iff.mp found).choose
  have byte := input.bytes i b (by rwa [List.getElem?_append_left live])
  refine (read_same _ _ ?_).trans byte
  intro k lo hi
  unfold payload at lo hi
  rw [List.length_append] at lo hi
  exact span.keep (by omega) (by omega)

theorem Linked.takeSpan (linked : Linked text bytes addr policy compact take)
    (hit : Link.AtPC text domain s fuel (policy+167) w m)
    (active : Active domain v w pc m) (size : w 11 = xs.length)
    (above : v 2 ≤ v 11) (header : Mapped domain 24 (v 11))
    (input : OperandReader (v 11) p len m (xs++rest))
    (nonnull : p ≠ 0) (room : p+len < 2^64) :
    let a := Const.span v m p len xs rest
    ∃ t, Active domain v t pc a ∧ t 10 = 1 ∧
      Link.AtPC text domain s (fuel+22) (policy+171) t a := by
  have image := linked.span.toImage
  have setup := hit.then_tail image (by decide) (linked.code.span rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call linked.code.call _)
  have := active.stack.top
  have := active.stack.fits 2
  let t := put (put (put w 12 (rv.plus (w 2) 16)) 10 (rv.plus (w 19) 0)) 1 (address (policy+171))
  have rd : t 10 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dst : t 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have total := Nat.sub_add_cancel input.remaining
  obtain ⟨_, steps, ready, mem⟩ := call
  obtain ⟨u, kept, ok, _, done, result⟩ := verifier_take (r := t) (pc := policy+171)
    (pos := len-(xs++rest).length) (left := (xs++rest).length) (data := p)
    linked.span ready mem rfl (by rw [rd]; exact input.room) (by omega)
    (by rw [total]; exact input.fits) (by omega) (by rw [rd]; exact header)
    (by rw [rd]; exact input.data) (by rw [rd, total]; exact input.size)
    (by rw [rd]; exact input.pos)
  have sizeEq : t 11 = xs.length := size
  rw [sizeEq, if_pos (by simp)] at ok
  rw [rd, dst, sizeEq, output input nonnull room] at result
  have frame : Frame domain v t pc m :=
    ((active.put 12 _ (by decide)).put 10 _ (by decide)).put 1 _ (by decide)
  refine ⟨u, ⟨frame.keep kept ?_, (kept 8 rfl).trans active.machine, (kept 9 rfl).trans active.dest,
    (kept 18 rfl).trans active.kind, (kept 19 rfl).trans active.reader⟩,
    ok, _, steps.append done, result⟩
  exact fun i lo hi => span.keep (by omega) (by omega)

theorem Linked.transfer {operand writer : Nat}
    (linked : Linked text bytes addr policy compact take)
    (handler : Move.Code (loadLinked text 0) policy operand writer)
    (hit : Link.AtPC text domain s fuel (policy+167) w m)
    (active : Active domain v w pc m) (size : w 11 = xs.length)
    (above : v 2 ≤ v 11) (header : Mapped domain 24 (v 11))
    (input : OperandReader (v 11) p len m (xs++rest))
    (wire : Mapped domain len p) (nonnull : p ≠ 0) (room : p+len < 2^64)
    (apart : p+len ≤ base v ∨ v 2 ≤ p) :
    let a := Const.span v m p len xs rest
    ∃ f t, Move.Write domain v t pc policy a (payload p len xs rest) xs ∧
      Link.AtPC text domain s f writer t a := by
  obtain ⟨u, live, valid, back⟩ := linked.takeSpan hit active size above header input nonnull room
  have image := linked.span.toImage
  have test := linked.code.present u
  rw [if_neg (by omega)] at test
  have start := back.then_tail image (by decide) test
  let a := Const.span v m p len xs rest
  let t := put (put u 12 (payload p len xs rest)) 13 xs.length
  have := active.stack.top
  have := active.stack.fits 2
  have payloadBytes := span.borrow input active.stack wire room apart
  have ptr : readLE a 8 (base v+16) = payload p len xs rest := by
    have := payloadBytes.room
    unfold a Const.span
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  have length : readLE a 8 (base v+24) = xs.length := by
    have := input.remaining
    rw [List.length_append] at this
    unfold a Const.span
    rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  have write : Link.AtPC text domain s (fuel+26) (policy+839) t a := by
    apply start.then_segment image (k := 3) (by decide)
    rw [linked.code.payload, live.sp,
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) ptr
      (.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) length (.tail _ _ _ _))
  exact ⟨_, handler.transfer image write ((live.put 12 _ (by decide)).put 13 _ (by decide))
    live.machine live.dest rfl rfl payloadBytes⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Const
