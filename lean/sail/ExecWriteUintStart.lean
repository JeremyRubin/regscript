import ExecWriteUintCode

/-! The unsigned word comparison accepts widths one through eight.
  Its failure precedes the spill. The sentinel one byte below the
  output may wrap at address zero and is never dereferenced. -/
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
  stop : w 14 = rv.plus (v 2-16) (2^64-1)

private theorem checked (small : width ≤ 255) :
    rv.addWord width (2^64-9) ≥ rv.plus 0 (2^64-8) ↔ 1 ≤ width ∧ width ≤ 8 := by
  simp only [rv, add, addw, sx]
  split <;> omega

private theorem zeroExtend (small : width ≤ 255) :
    rv.right (rv.left width 32) 32 = width := by
  simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem enterFrame (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (mapped : Mapped domain 16 (v 2-16)) (room : 16 ≤ v 2)
    (size : v 13 = width) (small : width ≤ 255) :
    Cursor domain v (setup rv (tested rv v) (v 2-16)) pc
      (storeLE m 8 (v 2-16+8) (v 1)) width := by
  have held (op : Alu) : Frame domain v (setup op (tested op v) (v 2-16)) pc
      (storeLE m 8 (v 2-16+8) (v 1)) := by
    have kept : Preserved v (tested op v) := by
      unfold tested
      exact Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
    unfold setup
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact ⟨fits, link, mapped, room, rfl, fun i q _ sp => (if_neg sp).trans (kept i q),
      read_store m 8 _ _ (fits 1)⟩
  have reg (op : Alu) :
      let w := setup op (tested op v) (v 2-16)
      w 10 = v 10 ∧ w 11 = v 11 ∧ w 13 = op.right (op.left (v 13) 32) 32 ∧
      w 14 = op.plus (v 2-16) (2^64-1) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨x, y, z, stop⟩ := reg rv
  rw [size, zeroExtend small] at z
  exact ⟨held rv, x, y, z, stop⟩

theorem Code.start (code : Code (loadLinked text 0) site writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site v m)
    (fits : ∀ i, v i < 2^64) (link : v 1 = address pc)
    (mapped : Mapped domain 16 (v 2-16)) (room : 16 ≤ v 2)
    (value : v 12 = n) (size : v 13 = width) (small : width ≤ 255) :
    if 1 ≤ width ∧ width ≤ 8 then
      let a := storeLE m 8 (v 2-16+8) (v 1)
      ∃ w, Cursor domain v w pc a width ∧ w 12 = n ∧ w 15 = v 2-16+(width-1) ∧
        Link.AtPC text domain s (fuel+3+6) (site+11) w a
    else PolicyOp.Answer text domain s v pc m false := by
  have regs (op : Alu) :
      tested op v 14 = op.addWord (v 13) (2^64-9) ∧ tested op v 15 = op.plus 0 (2^64-8) :=
    ⟨rfl, rfl⟩
  have test := code.check rv v
  dsimp only at test
  rw [(regs rv).1, (regs rv).2, size] at test
  have top := fits 2
  split
  · rename_i valid
    rw [if_pos ((checked small).mpr valid)] at test
    have next := hit.then_tail image (by decide) test
    refine ⟨_, enterFrame fits link mapped room size small, value, ?_, ?_⟩
    · have ptr (op : Alu) : setup op (tested op v) (v 2-16) 15 =
          op.plus (op.plus (v 2-16) (2^64-1)) (op.right (op.left (v 13) 32) 32) := rfl
      rw [ptr, size, zeroExtend small]
      simp only [rv, add]
      omega
    apply next.then_segment image (by decide)
    rw [code.enter]
    dsimp only
    rw [show tested rv v 2 = v 2 from rfl,
      show rv.plus (v 2) (2^64-16) = v 2-16 by simp only [rv, add]; omega,
      show rv.plus (v 2-16) 8 = v 2-16+8 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  rename_i bad
  rw [if_neg (mt (checked small).mp bad)] at test
  have next := hit.then_tail image (by decide) test
  have t : Preserved v (tested rv v) := by
    unfold tested
    exact Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
  refine ⟨fuel+3+2, _, t.trans (.put_reg _ 10 0 rfl), rfl, ?_⟩
  apply next.then_segment image (by decide)
  rw [code.reject, t 1 rfl, link, target_aligned (link ▸ fits 1) (by unfold address origin; omega),
    dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Uint
