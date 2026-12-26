import ExecHashFrame
import ExecPolicyNumberFold
import RegScript.SLHFields

/-! CHAIN and PATH use the same big-endian index loop. It rejects
  operands wider than a word before dereferencing the payload pointer. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc site slot start fuel p : Nat} {xs : Bytes}

def indexStep (op : Alu) (w : Registers) (b : Nat) :=
  let hi := op.left (w 19) 8
  let t := put (put w 12 b) 19 hi
  put (put t 10 (op.plus (w 10) 1)) 19 (op.join hi b)

structure IndexCode (code : List Insn) (site slot reject : Nat) : Prop where
  size : ∀ op w, runSegment code op 3 site w =
    .read 8 (op.plus (w 2) (slot+8)) fun n =>
      let t := put (put w 11 n) 10 (op.plus 0 8)
      if t 10 < n then .tail (address reject) t else .tail (address (site+3)) t
  zero : ∀ op w, runSegment code op 2 (site+3) w =
    let t := put w 19 (op.plus 0 0)
    if w 11 = 0 then .tail (address (site+12)) t else .tail (address (site+5)) t
  pointer : ∀ op w, runSegment code op 2 (site+5) w =
    .read 8 (op.plus (w 2) slot) fun p =>
      .tail (address (site+7)) (put (put w 10 p) 11 (op.plus p (w 11)))
  step : ∀ op w, runSegment code op 5 (site+7) w =
    .read 1 (op.plus (w 10) 0) fun b =>
      let t := indexStep op w b
      if t 10 ≠ w 11 then .tail (address (site+7)) t else .tail (address (site+12)) t

private theorem IndexCode.loop {b : UInt8} {acc reject : Nat}
    (code : IndexCode (loadLinked text 0) site slot reject) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+7) w m) (active : Active domain v w pc m)
    (value : SourceOp.Borrow domain m p (b::xs)) (ptr : w 10 = p)
    (limit : w 11 = p+(b::xs).length) (word : w 19 = acc.toUInt64.toNat) :
    ∃ n u, Active domain v u pc m ∧
      u 19 = ((b::xs).foldl (fun k d => k*256+d.toNat) acc).toUInt64.toNat ∧
      Link.AtPC text domain s n (site+12) u m := by
  induction xs generalizing p acc b w fuel
  all_goals
    have := value.room
    simp only [List.length_cons] at this limit
    let t := indexStep rv w b.toNat
    have live : Active domain v t pc m := by
      unfold t indexStep
      iterate 4 refine Active.put ?_ _ _ (by decide)
      exact active
    have next : t 10 = p+1 := by
      change rv.plus (w 10) 1 = _
      rw [ptr]
      exact Nat.mod_eq_of_lt (by omega)
    have endPtr : t 11 = w 11 := rfl
    have result : t 19 = (acc*256+b.toNat).toUInt64.toNat := by
      have joined := PolicyOp.Number.joined acc b
      rw [← word] at joined
      exact joined
    have step : Link.AtPC text domain s (fuel+5)
        (if t 10 ≠ w 11 then site+7 else site+12) t m := by
      apply hit.then_segment image (by decide)
      rw [code.step,ptr,show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi =>
        value.mapped i lo (by simp only [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      change Link.Reaches domain (if t 10 ≠ w 11 then _ else _) _ _
      split <;> exact Link.Reaches.tail _ _ _ _
  case nil =>
    rw [List.length_nil] at limit
    rw [if_neg (by omega)] at step
    exact ⟨_, t, live, result, step⟩
  case cons c cs ih =>
    rw [if_pos (by omega)] at step
    exact ih step live value.tail next (by rw [List.length_cons]; omega) result

theorem IndexCode.run (code : IndexCode (loadLinked text 0) site slot (start+287))
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site w m) (active : Active domain v w pc m)
    (inside : slot+16 ≤ 1224) (ptr : readLE m 8 (base v+slot) = p)
    (size : readLE m 8 (base v+(slot+8)) = xs.length) (value : SourceOp.Borrow domain m p xs) :
    if xs.length ≤ 8 then
      ∃ n u, Active domain v u pc m ∧ u 19 = VM.unsigned xs ∧
        Link.AtPC text domain s n (site+12) u m
    else PolicyOp.Answer text domain s v pc m false := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := put (put w 11 xs.length) 10 8
  have held : Active domain v t pc m :=
    (active.put 11 _ (by decide)).put 10 _ (by decide)
  have checked : Link.AtPC text domain s (fuel+3)
      (if 8 < xs.length then start+287 else site+3) t m := by
    apply hit.then_segment image (by decide)
    rw [code.size,active.sp,show rv.plus (base v) (slot+8) = base v+(slot+8) from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) size ?_
    change Link.Reaches domain (if 8 < xs.length then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i bound
  case isFalse =>
    rw [if_pos (by omega)] at checked
    exact held.toFrame.abort layout image checked
  rw [if_neg (by omega)] at checked
  let r := put t 19 0
  have live : Active domain v r pc m := held.put 19 _ (by decide)
  have test : runSegment (loadLinked text 0) rv 2 (site+3) t =
      if xs.length = 0 then .tail (address (site+12)) r else .tail (address (site+5)) r :=
    code.zero rv t
  by_cases empty : xs.length = 0
  · rw [if_pos empty] at test
    refine ⟨_, r, live, ?_, checked.then_tail image (by decide) test⟩
    rw [List.length_eq_zero_iff.mp empty]
    rfl
  rw [if_neg empty] at test
  have nonempty := checked.then_tail image (by decide) test
  let u := put (put r 10 p) 11 (rv.plus p xs.length)
  have next : Link.AtPC text domain s (fuel+3+2+2) (site+7) u m := by
    apply nonempty.then_segment image (by decide)
    rw [code.pointer,live.sp,show rv.plus (base v) slot = base v+slot from
      Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega))
      ptr (.tail _ _ _ _)
  have current : Active domain v u pc m := (live.put 10 _ (by decide)).put 11 _ (by decide)
  have limit : u 11 = p+xs.length := Nat.mod_eq_of_lt value.room
  have fit : (VM.unsigned xs).toUInt64.toNat = VM.unsigned xs :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (VM.unsigned_lt xs)
      (Nat.pow_le_pow_right (by decide : 0 < 256) bound))
  rw [← fit]
  cases xs with
  | nil => contradiction
  | cons b xs => exact code.loop (acc := 0) image next current value rfl limit rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
