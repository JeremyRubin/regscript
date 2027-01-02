import ExecReductionL1Input

/-! After the last group, at most fifteen bytes remain. The tail
    skips its loads at length zero and reloads the saved flags before
    entering the shared serializer. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {text : List Nat} {pc start fuel acc i : Nat} {full : Bool}
  {flags : UInt8} {xs ys : List UInt8}

theorem Kept.writer (same : Kept full w t) (active : Writer domain v w pc m) :
    Writer domain v t pc m := by
  refine ⟨⟨active.stack, (same 2 (by cases full <;> decide)).trans active.sp,
    ?_, active.stored⟩, (same 8 (by cases full <;> decide)).trans active.machine,
    (same 9 (by cases full <;> decide)).trans active.dest⟩
  intro j quiet sp free
  rw [same j, active.fixed j quiet sp free]
  simp [volatile] at quiet
  simp [slots] at free
  cases full <;> simp [changes] <;> omega

private theorem reload (code : L1Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+647) w m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (saved : readLE m 1 (base v+1558) = flags.toNat) (total : w 12 = acc) :
    Done text domain s v pc start m flags acc := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := put w 10 flags.toNat
  have held : Writer domain v t pc m :=
    ⟨active.toFrame.put 10 _ (by decide), active.machine, active.dest⟩
  refine ⟨fuel+2, t, held, rfl, total, hit.then_segment image (by decide) ?_⟩
  rw [code.flags, active.sp, show rv.plus (base v) 1558 = base v+1558 from
    Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun j lo hi => mapped j (by omega) (by omega))
    saved (.tail _ _ _ _)

theorem L1Code.tail (code : L1Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+635) w m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (saved : readLE m 1 (base v+1558) = flags.toNat)
    (left : SourceOp.Borrow domain m (w 18) xs) (right : SourceOp.Borrow domain m (w 10) ys)
    (len : w 14 = xs.length) (size : ys.length = xs.length)
    (total : w 12 = acc) (bound : acc ≤ i*255) (small : i+xs.length ≤ 520) :
    Done text domain s v pc start m flags ((xs.zip ys).foldl (ReleaseReduction.step .l1) acc) := by
  have test := code.tailTest w
  by_cases empty : xs = []
  · subst xs
    rw [if_pos (show w 14 = 0 from len)] at test
    exact reload code image (hit.then_tail image (by decide) test) active mapped saved total
  have := List.length_pos_iff.mpr empty
  rw [if_neg (by omega)] at test
  let u := put w 14 (rv.plus (w 10) (w 14))
  have endPtr : u 14 = u 10+ys.length := by
    have := right.room
    change rv.plus (w 10) (w 14) = w 10+ys.length
    rw [len, ← size]
    exact Nat.mod_eq_of_lt (by omega)
  have held : Writer domain v u pc m :=
    ⟨active.toFrame.put 14 _ (by decide), active.machine, active.dest⟩
  have next := (hit.then_tail image (by decide) test).then_tail image (by decide) (code.tailEnd rv w)
  obtain ⟨_, _, same, result, done⟩ := code.bytes (full := false) (w := u) image next
    left right endPtr empty size total bound small
  exact reload code image done (same.writer held) mapped saved result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
