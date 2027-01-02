import ExecReductionL1Group

/-! Repeatedly take sixteen pairs while a full group remains, then
    hand the exact suffix to the short loop. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel acc i : Nat}
  {flags : UInt8} {xs ys : List UInt8}

private theorem runGroups {w : Registers} {fuel acc i : Nat} {xs ys : List UInt8}
    (code : L1Code (loadLinked text 0) start)
    (image : Link.Image text) (mapped : Mapped domain 1648 (base v))
    (saved : readLE m 1 (base v+1558) = flags.toNat)
    (hit : Link.AtPC text domain s fuel (start+440) w m)
    (cur : GroupState domain v w pc m xs ys acc i) (room : 16 ≤ xs.length) :
    Done text domain s v pc start m flags ((xs.zip ys).foldl (ReleaseReduction.step .l1) acc) := by
  obtain ⟨u, _, state, next⟩ := code.groupStep image hit cur room
  have splitAt : (xs.zip ys).foldl (ReleaseReduction.step .l1) acc =
      ((xs.drop 16).zip (ys.drop 16)).foldl (ReleaseReduction.step .l1) (sum16 xs ys acc) := by
    rw [← l1_group]
    simp only [sum16, List.zip, List.take_zipWith, List.drop_zipWith]
  rw [splitAt]
  by_cases more : 16 ≤ (xs.drop 16).length
  · rw [if_pos more] at next
    exact runGroups code image mapped saved next state more
  rw [if_neg more] at next
  exact code.tail image next state.toWriter mapped saved state.left
    (state.right.short (by rw [state.size]; omega)) state.length state.size state.total
    state.bound state.small
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

def stride (p : Nat) := if p = 0 then 0 else 16

private theorem strideEq (p : Nat) : rv.left (rv.ltU 0 p) 4 = stride p := by
  change slli (sltu 0 p) 4 = _
  by_cases zero : p = 0
  · subst p; rfl
  rw [sltu, if_pos (Nat.pos_of_ne_zero zero), stride, if_neg zero]
  rfl

theorem L1Code.fold (code : L1Code (loadLinked text 0) start)
    (image : Link.Image text)
    (resume : ∀ {dest r}, runSegment (loadLinked text 0) rv 2 (start+432) w =
      .tail (address dest) r → Link.AtPC text domain s fuel dest r m)
    (active : Writer domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (saved : readLE m 1 (base v+1558) = flags.toNat)
    (left : SourceOp.Borrow domain m (w 18) xs) (right : Input domain m (w 19) (stride (w 13)) ys)
    (len : w 14 = xs.length) (size : ys.length = xs.length) (small : xs.length ≤ 520) :
    Done text domain s v pc start m flags ((xs.zip ys).foldl (ReleaseReduction.step .l1) 0) := by
  let t := put w 10 (rv.plus 0 16)
  have test := code.test rv w
  dsimp only at test
  rw [show put w 10 (rv.plus 0 16) 10 = 16 from rfl, len] at test
  have held : Writer domain v t pc m :=
    ⟨active.toFrame.put 10 _ (by decide), active.machine, active.dest⟩
  have room := right.room
  have ptr : rv.plus (t 19) 0 = w 19 := Nat.mod_eq_of_lt (by change w 19+0 < _; omega)
  by_cases short : xs.length < 16
  · rw [if_pos short] at test
    let u := put (put t 12 (rv.plus 0 0)) 10 (rv.plus (t 19) 0)
    have live : Writer domain v u pc m :=
      ⟨(held.toFrame.put 12 _ (by decide)).put 10 _ (by decide), held.machine, held.dest⟩
    have beginPC := (resume test).then_tail image
      (by decide) (code.short rv t)
    exact code.tail (w := u) image beginPC live mapped saved left
      (by rw [show u 10 = w 19 from ptr]; exact right.short (by omega)) len size rfl
      (i := 0) (by decide) (by omega)
  rw [if_neg short] at test
  let u := groups rv t
  have live : Writer domain v u pc m := by
    refine ⟨?_, held.machine, held.dest⟩
    unfold u groups
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact held.toFrame
  have cursorEq : u 10 = w 19 := ptr
  have step : u 13 = stride (w 13) := strideEq _
  have init : GroupState domain v u pc m xs ys 0 0 := by
    refine ⟨live, left, ?_, len, size, rfl, Nat.zero_le _, by omega, Nat.le_refl 0, ?_, rfl⟩
    · rwa [cursorEq, step]
    rw [cursorEq, show u 11 = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    rfl
  exact runGroups code image mapped saved
    ((resume test).then_tail image (by decide) (code.init rv t))
    init (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
