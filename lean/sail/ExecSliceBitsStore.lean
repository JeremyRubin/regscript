import ExecSliceBitsAlu

/-! Every store is contained in the scalar buffer. Advancing the
  cursor retains the original width and all addresses needed for
  the next read. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace BitsCode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc slice fuel ptr width pad start bits n : Nat} {data : Bytes}

variable {b : UInt8}

theorem appendByte {out : Bytes} (stack : Stack domain v pc)
    (before : SourceOp.Borrow domain m (base v) out) (len : out.length = pad) (space : pad < 255)
    (b : UInt8) : SourceOp.Borrow domain (storeLE m 1 (base v+pad) b.toNat) (base v) (out ++ [b]) := by
  have := stack.top
  have := stack.fits 2
  have count : (out ++ [b]).length = pad+1 := by simp [len]
  refine ⟨by omega, fun i lo hi => stack.scratch i lo (by omega), ?_⟩
  intro i c item
  have := (List.getElem?_eq_some_iff.mp item).choose
  by_cases old : i < out.length
  · rw [List.getElem?_append_left old] at item
    exact (read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans (before.bytes i c item)
  have eq : i = pad := by omega
  rw [List.getElem?_append_right (by omega), len, eq, Nat.sub_self] at item
  have val : b = c := Option.some.inj item
  rw [eq, val]
  exact read_store _ _ _ _ c.toNat_lt

theorem write (code : BitsCode (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+303) w m)
    (cur : Cursor domain v w pc m ptr width pad start bits) (size : w 14 = n)
    (value : w 15 &&& ((1 <<< n)-1) = b.toNat)
    (bound : n ≤ 8) (left : n ≤ bits) (small : bits ≤ 255) (offset : start ≤ 8*520)
    (space : pad < width) (limit : width ≤ 255) :
    let a := storeLE m 1 (base v+pad) b.toNat
    ∃ t, Cursor domain v t pc a ptr width (pad+1) (start+n) (bits-n) ∧
      Link.AtPC text domain s (fuel+8) (if pad+1 = width then slice+323 else slice+311) t a := by
  have := cur.stack.top
  have := cur.stack.fits 2
  have held : Active domain v (advance rv w) pc m :=
    (((((cur.toActive.put 16 _ (by decide)).put 21 _ (by decide)).put 16 _ (by decide)).put 15 _
      (by decide)).put 19 _ (by decide)).put 25 _ (by decide)
  have fields (op : Alu) :
      advance op w 19 = op.plus (w 19) 1 ∧ advance op w 21 = op.plus (w 14) (w 21) ∧
      advance op w 25 = op.subWord (w 25) (w 14) ∧
      masked op w 15 = op.mask (w 15) (op.xor (op.leftWord (w 13) (w 14)) (2^64-1)) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have dst : advance rv w 19 = base v + (pad+1) := by
    rw [(fields rv).1, cur.dst, ← Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  have pos : advance rv w 21 = start+n := by
    rw [(fields rv).2.1, cur.pos, size, Nat.add_comm]
    exact Nat.mod_eq_of_lt (by omega)
  have rest : advance rv w 25 = bits-n := by
    rw [(fields rv).2.2.1, cur.left, size, subExact left (by omega)]
  have result : masked rv w 15 = b.toNat := by
    rw [(fields rv).2.2.2, cur.ones, size, maskExact bound]
    exact value
  refine ⟨_, ⟨held.keep (.refl _) (fun k lo _ => store_outside _ _ _ _ _ (by omega)),
    cur.src, cur.stop, cur.eight, cur.ones, cur.size, dst, pos, rest⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.store, cur.dst, result,
    show rv.plus (base v+pad) 0 = base v+pad from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (show rv.byte b.toNat = b.toNat from Nat.mod_eq_of_lt b.toNat_lt) ?_
  dsimp only
  rw [dst, show advance rv w 11 = base v + width from cur.stop]
  simp only [Nat.add_right_inj]
  split <;> exact Link.Reaches.tail _ _ _ _

end BitsCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
