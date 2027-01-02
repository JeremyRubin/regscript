import ExecWriteUintCode

/-! The caller provides the width bound. The writer saves the return
  address and positions the first byte at the end of its buffer. -/
namespace RegScript.RV64.SailProof.Uint

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 120000

variable {domain : Nat → Prop} {s back : Cpu} {v w u : Registers} {m a r : RAM}
  {text : List Nat} {pc site writer fuel n width k : Nat} {xs : List UInt8} {ok : Bool}

structure Cursor (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (width : Nat) : Prop extends Frame domain v w pc m where
  arg : w 10 = v 10
  dst : w 11 = v 11
  size : w 13 = width
  big : w 14 = 0
  buf : w 5 = v 2-16
  neg : w 16 = rv.subWord 0 width

private theorem enterFrame (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (mapped : Mapped domain 16 (v 2-16)) (room : 16 ≤ v 2)
    (size : v 13 = width) (big : v 14 = 0) :
    Cursor domain v (setup rv v (v 2-16)) pc
      (storeLE m 8 (v 2-16+8) (v 1)) width := by
  have held (op : Alu) : Frame domain v (setup op v (v 2-16)) pc
      (storeLE m 8 (v 2-16+8) (v 1)) := by
    unfold setup
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact ⟨fits, link, mapped, room, rfl, fun _ _ _ sp => if_neg sp,
      read_store m 8 _ _ (fits 1)⟩
  have top := fits 2
  have buf : rv.plus (v 2-16) 0 = v 2-16 := Nat.mod_eq_of_lt (by omega)
  have neg : rv.subWord 0 (v 13) = rv.subWord 0 width := congrArg (rv.subWord 0) size
  exact ⟨held rv, rfl, rfl, size, big, buf, neg⟩

private theorem initialOffset (positive : 1 ≤ width) (small : width ≤ 8) :
    rv.plus width (2^64-1) = width-1 := by
  simp only [rv, add]
  omega

theorem Code.start (code : Code (loadLinked text 0) site writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site v m)
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (mapped : Mapped domain 16 (v 2-16)) (room : 16 ≤ v 2)
    (value : v 12 = n) (size : v 13 = width) (big : v 14 = 0) (valid : 1 ≤ width ∧ width ≤ 8) :
    let a := storeLE m 8 (v 2-16+8) (v 1)
    ∃ w, Cursor domain v w pc a width ∧ w 12 = n ∧ (w 17 = width-1 ∧ w 15 = 0) ∧
      Link.AtPC text domain s (fuel+7) (site+16) w a := by
  have top := fits 2
  have index : rv.plus (v 13) (2^64-1) = width-1 := by
    rw [size, initialOffset valid.1 valid.2]
  let w := setup rv v (v 2-16)
  have indexReg (op : Alu) : setup op v (v 2-16) 17 = op.plus (v 13) (2^64-1) := rfl
  refine ⟨w, enterFrame fits link mapped room size big, value, ⟨(indexReg rv).trans index,rfl⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.enter]
  dsimp only
  rw [show rv.plus (v 2) (2^64-16) = v 2-16 by simp only [rv, add]; omega,
    show rv.plus (v 2-16) 8 = v 2-16+8 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Uint
