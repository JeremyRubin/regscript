import ExecSliceBitsCode

/-! The loop carries a bounded input pointer and a half-open
  output interval. Register 14 records the number of bits consumed
  by the current field, including a partial first field. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace BitsCode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc slice fuel ptr width pad start bits n : Nat} {data : Bytes}

structure Cursor (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (ptr width pad start bits : Nat) : Prop extends Active domain v w pc m where
  src : w 10 = ptr
  stop : w 11 = base v + width
  eight : w 12 = 8
  ones : w 13 = 2^64-1
  size : w 19 = width
  dst : w 20 = base v + pad
  pos : w 23 = start
  left : w 24 = bits

theorem Cursor.put (cur : Cursor domain v w pc m ptr width pad start bits)
    (reg val : Nat) (ok : reg = 14 ∨ reg = 15 ∨ reg = 16 ∨ reg = 17) :
    Cursor domain v (RV64.put w reg val) pc m ptr width pad start bits := by
  rcases ok with rfl|rfl|rfl|rfl <;>
    exact ⟨cur.toActive.put _ _ (by decide), cur.src, cur.stop, cur.eight, cur.ones,
      cur.size, cur.dst, cur.pos, cur.left⟩

def chunk (bits : Nat) := if bits%8 = 0 then 8 else bits%8

theorem beginLoop (code : BitsCode (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+188) w m)
    (active : Active domain v w pc m) (size : w 19 = width) (offset : w 20 = pad)
    (pos : w 23 = start) (left : w 24 = bits) (pointer : readLE m 8 (base v+256) = ptr)
    (bound : width ≤ 255) (room : pad ≤ width) :
    ∃ t, Cursor domain v t pc m ptr width pad start bits ∧
      Link.AtPC text domain s (fuel+7) (slice+209) t m := by
  have := active.stack.fits 2
  have := active.stack.top
  have held : Active domain v (setup rv w ptr) pc m :=
    (((((active.put 10 _ (by decide)).put 11 _ (by decide)).put 20 _ (by decide)).put 11 _
      (by decide)).put 12 _ (by decide)).put 13 _ (by decide)
  have value (op : Alu) :
      setup op w ptr 11 = op.plus (op.plus (w 2) 0) (w 19) ∧
      setup op w ptr 20 = op.plus (op.plus (w 2) 0) (w 20) := ⟨rfl, rfl⟩
  have eq : rv.plus (w 2) 0 = base v := by
    rw [active.sp]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, ⟨held, rfl, ?_, rfl, rfl, size, ?_, pos, left⟩, ?_⟩
  · rw [(value rv).1, eq, size]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [(value rv).2, eq, offset]
    exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.init, active.sp, show rv.plus (base v) 256 = base v+256 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega))
    pointer (Link.Reaches.tail _ _ _ _)

theorem select (code : BitsCode (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+209) w m)
    (cur : Cursor domain v w pc m ptr width pad start bits) :
    ∃ k t, Cursor domain v t pc m ptr width pad start bits ∧ t 14 = chunk bits ∧
      Link.AtPC text domain s k (slice+212) t m := by
  let r := put w 14 (rv.mask (w 24) 7)
  have held : Cursor domain v r pc m ptr width pad start bits := cur.put _ _ (by decide)
  have branch := code.count rv w
  have rem : put w 14 (rv.mask (w 24) 7) 14 = bits%8 := by
    rw [cur.left]
    exact Nat.and_two_pow_sub_one_eq_mod bits 3
  dsimp only at branch
  rw [rem] at branch
  unfold chunk
  split
  · rename_i full
    rw [if_neg (fun h => h full)] at branch
    have next := hit.then_tail image (by decide) branch
    exact ⟨_, _, held.put 14 _ (by decide), rfl, next.then_tail image (by decide) (code.full rv r)⟩
  rename_i partialByte
  rw [if_pos partialByte] at branch
  exact ⟨_, _, held, rem, hit.then_tail image (by decide) branch⟩

end BitsCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
