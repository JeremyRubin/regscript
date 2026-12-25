import ExecDigitsBitsCode

/-! The two bit cursors advance together. A byte store cannot
  overwrite any saved register or a subsequent source byte. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace DigitsBits

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel ptr width count off i : Nat} {data : Bytes}

theorem write (code : DigitsBits (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+403) w m)
    (cur : Cursor domain v w pc m ptr off width count i) {b : UInt8}
    (value : rv.mask (w 6) (w 16) = b.toNat)
    (bits : off+width ≤ 8*520) (space : i < count) (limit : count ≤ 64) :
    let a := storeLE m 1 (base v+536 + i) b.toNat
    ∃ t, Cursor domain v t pc a ptr (off+width) width count (i+1) ∧
      Link.AtPC text domain s (fuel+6) (if i+1 = count then start+618 else start+409) t a := by
  have := cur.stack.top
  have := cur.stack.fits 2
  have held : Preserved w (advance rv w) := by
    unfold advance
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have fields (op : Alu) :
      advance op w 14 = op.plus (w 14) 1 ∧ advance op w 5 = op.plus (w 5) (w 11) ∧
      advance op w 10 = op.plus (w 10) (w 11) := ⟨rfl, rfl, rfl⟩
  have dst : advance rv w 14 = base v+536+(i+1) := by
    rw [(fields rv).1, cur.dst, ← Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  have pos : advance rv w 10 = off+width := by
    rw [(fields rv).2.2, cur.pos, cur.size]
    exact Nat.mod_eq_of_lt (by omega)
  have idx : advance rv w 5 = off+width := by
    rw [(fields rv).2.1, cur.cursor, cur.size]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, ⟨⟨cur.toFrame.keep held (fun k lo _ => store_outside _ _ _ _ _ (by omega)),
    cur.machine, cur.dest, cur.reader⟩, pos, idx, cur.size, cur.src, cur.length, dst,
    cur.limit, cur.mask, cur.eight⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.store, cur.dst, value,
    show rv.plus (base v+536 + i) 0 = base v+536 + i from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (show rv.byte b.toNat = b.toNat from Nat.mod_eq_of_lt b.toNat_lt) ?_
  dsimp only
  rw [dst, cur.limit]
  simp only [Nat.add_right_inj]
  split <;> exact Link.Reaches.tail _ _ _ _

end DigitsBits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
