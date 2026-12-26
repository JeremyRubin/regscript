import ExecPolicyUnpackStep

/-! Both byte orders use the same fold. At loop entry the forward
  index counts consumed bytes and the reverse index counts bytes
  after the next one. Thus a nonempty suffix always has an index. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unpack

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 120000

open Verifier WalkBatch.Preflight.Replay

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy fuel p i acc : Nat} {format b : UInt8} {xs ys : Bytes}

private def Order (xs ys : Bytes) (format : UInt8) (i : Nat) :=
  ∀ j b, ys[j]? = some b →
    xs[if format = 1 then ys.length-1-j else i+j]? = some b

private theorem Order.start :
    Order xs (if format = 1 then xs.reverse else xs) format 0 := by
  intro j b found
  by_cases little : format = 1
  · rw [if_pos little] at found
    have size := (List.getElem?_eq_some_iff.mp found).choose
    rw [List.length_reverse] at size
    rw [List.getElem?_reverse size] at found
    rw [if_pos little, if_pos little, List.length_reverse]
    exact found
  simpa only [little, ↓reduceIte, Nat.zero_add] using found

private theorem Order.tail (order : Order xs (b::ys) format i) : Order xs ys format (i+1) := by
  intro j x found
  have next := order (j+1) x found
  rw [List.length_cons] at next
  rw [show i+1+j = i+(j+1) by omega, show ys.length-1-j = ys.length+1-1-(j+1) by omega]
  exact next

private theorem Unsigned.loop (code : Unsigned (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+570) w m)
    (state : Loop domain v w pc m p format i ys.length acc)
    (value : SourceOp.Borrow domain m p xs) (order : Order xs (b::ys) format i)
    (small : i+ys.length < 8) :
    Prepared text domain s v pc policy m 1
      ((b::ys).foldl (fun a x => a*256+x.toNat) acc).toUInt64 := by
  induction ys generalizing fuel w i acc b with
  | _ =>
    obtain ⟨f, t, loop, idx, read⟩ := code.pick image hit state small
    have found : xs[t 16]? = some b := by
      rw [idx]
      simpa only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, Nat.add_zero]
        using order 0 b rfl
    obtain ⟨g, u, step, next⟩ := code.readByte image read loop small value found
    first
    | rw [if_pos (by rfl)] at next
      exact ⟨_, _, step.toLive, step.price, step.word, next⟩
    | rename_i c cs ih
      rw [if_neg (by simp)] at next
      rw [if_neg (by simp), List.length_cons, Nat.add_sub_cancel] at step
      rw [List.length_cons] at small
      exact ih next step order.tail (by omega)

private theorem Unsigned.convert (code : Unsigned (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+555) w m)
    (live : Live domain v w pc m) (span : Pair.Span domain v m 16 p xs)
    (tag : w 12 = format.toNat) (len : w 14 = xs.length) (small : xs.length ≤ 8) :
    Prepared text domain s v pc policy m 1
      (VM.unsigned (if format = 1 then xs.reverse else xs)).toUInt64 := by
  have test := code.empty w
  rw [len] at test
  let ys := if format = 1 then xs.reverse else xs
  have size : ys.length = xs.length := by unfold ys; split <;> simp
  have order : Order xs ys format 0 := Order.start
  change Prepared _ _ _ _ _ _ _ 1 (VM.unsigned ys).toUInt64
  cases shape : ys with
  | nil =>
    rw [shape, List.length_nil] at size
    rw [if_pos size.symm] at test
    have exit := (hit.then_tail image (by decide) test).then_tail image (by decide) (code.zero w)
    exact ⟨_, _, (live.put 18 0 (by decide)).put 10 1 (by decide), rfl, rfl, exit⟩
  | cons b tail =>
    rw [shape, List.length_cons] at size
    rw [shape] at order
    rw [if_neg (by omega)] at test
    have start := hit.then_tail image (by decide) test
    have go : Link.AtPC text domain s (fuel+1+7) (policy+570) (init rv w p) m := by
      apply start.then_segment image (by decide)
      rw [code.begin, live.offset 16 (by decide)]
      exact Link.Reaches.load (fun j lo hi => live.stack.mapped j (by omega) (by omega))
        span.pointer (.tail _ _ _ _)
    have rev : rv.plus (w 14) (2^64-1) = tail.length := by
      change (w 14 + (2^64-1))%2^64 = _
      omega
    have initial : Loop domain v (init rv w p) pc m p format 0 tail.length 0 := by
      have fields (op : Alu) :
          let t := init op w p
          Live domain v t pc m ∧ t 10 = op.plus 0 1 ∧ t 11 = op.plus 0 0 ∧
          t 12 = w 12 ∧ t 13 = p ∧ t 14 = op.plus (w 14) (2^64-1) ∧
          t 15 = op.plus 0 (2^64-1) ∧ t 18 = op.plus 0 0 := by
        refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        unfold init
        iterate 6 refine Live.put ?_ _ _ (by decide)
        exact live
      obtain ⟨held, price, i, saved, ptr, k, stop, acc⟩ := fields rv
      exact ⟨held, price, i, saved.trans tag, ptr, k.trans rev, stop, acc⟩
    exact code.loop image go initial span.value order (by omega)

theorem Unsigned.run (code : Unsigned (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+552) w m)
    (live : Live domain v w pc m) (span : Pair.Span domain v m 16 p xs)
    (tag : w 12 = format.toNat) (valid : format = 1 ∨ format = 2) :
    Converted text domain s v pc policy m (packFee xs.length) (ReleaseWords.unpack format xs) := by
  let t := put (put w 14 xs.length) 10 8
  have check : Link.AtPC text domain s (fuel+3)
      (if 8 < xs.length then policy+854 else policy+555) t m := by
    apply hit.then_segment image (by decide)
    rw [code.width, live.offset 24 (by decide)]
    refine Link.Reaches.load (fun j lo hi => live.stack.mapped j (by omega) (by omega)) span.size ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Live domain v t pc m :=
    (live.put 14 xs.length (by decide)).put 10 8 (by decide)
  by_cases wide : 8 < xs.length
  · rw [if_pos wide] at check
    have bad : ReleaseWords.unpack format xs = none := by
      rcases valid with rfl | rfl <;> simp [ReleaseWords.unpack, guard, Nat.not_le_of_lt wide, failure]
    rw [bad]
    exact held.toFrame.abort layout image check
  rw [if_neg wide] at check
  have ok : ReleaseWords.unpack format xs =
      some (VM.unsigned (if format = 1 then xs.reverse else xs)).toUInt64 := by
    rcases valid with rfl | rfl <;> simp [ReleaseWords.unpack, guard, Nat.le_of_not_lt wide]
  rw [ok, packFee, if_neg wide]
  exact code.convert image check held span tag rfl (Nat.le_of_not_lt wide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unpack
