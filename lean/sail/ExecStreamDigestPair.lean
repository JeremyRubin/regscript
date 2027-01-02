import ExecStreamDigestMemory

/-! One iteration consumes a descriptor, emits the length and payload
  descriptors and advances the three cursors by 16, 32 and 8 bytes. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

noncomputable section

open Verifier SegmentOp

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel sp ptr i n p table : Nat} {svc : Link.Services} {x : Bytes} {parts : List Bytes}
  {framed : Bool}

namespace Digest

structure Cursor (w : Registers) (sp i n : Nat) : Prop where
  src : w 13 = sp+192+16 * i+8
  dest : w 12 = sp+1240+32 * i+8
  len : w 15 = sp+3288+8 * i
  last : w 11 = sp+3288+8*n
  width : w 16 = 8

theorem Cursor.step (c : Cursor w sp i n) (room : sp+3800 < 2^64) (small : i < 64)
    (size p : Nat) :
    let u := pairRegs rv w size p
    Preserved w u ∧ u 10 = w 10 ∧ u 14 = w 14 ∧ Cursor u sp (i+1) n := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · unfold pairRegs
    iterate 11 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨?_, ?_, ?_, c.last, c.width⟩
  · change rv.plus (w 13) 16 = _
    rw [c.src]
    simp only [rv,add]
    omega
  · change rv.plus (w 12) 32 = _
    rw [c.dest]
    simp only [rv,add]
    omega
  change rv.plus (w 15) 8 = _
  rw [c.len]
  simp only [rv,add]
  omega

theorem emit (code : DigestCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+467) w m)
    (stack : Mapped domain 3800 sp) (room : sp+3800 < 2^64) (small : i < 64)
    (c : Cursor w sp i n)
    (addr : readLE m 8 (sp+192+16 * i) = p)
    (size : readLE m 8 (sp+192+16 * i+8) = x.length) :
    Link.AtPC text domain s (fuel+25) (if i+1 ≠ n then start+467 else start+492)
      (pairRegs rv w x.length p) (written m (sp+1240+32 * i) (sp+3288+8 * i) p x.length) := by
  let q := sp+192+16 * i
  let dst := sp+1240+32 * i
  let len := sp+3288+8 * i
  have src : rv.plus (w 13) 0 = q+8 := by
    rw [c.src]
    exact Nat.mod_eq_of_lt (by omega)
  have prev : rv.plus (w 13) (2^64-8) = q := by
    rw [c.src]; simp only [rv, add]; unfold q; omega
  have row : rv.plus (w 12) (2^64-8) = dst := by
    rw [c.dest]; simp only [rv, add]; unfold dst; omega
  have dest (k : Nat) (bound : k ≤ 16) : rv.plus (w 12) k = dst+(8+k) := by
    rw [c.dest]; simp only [rv, add]; unfold dst; omega
  have offset (k : Nat) (bound : k ≤ 8) : rv.plus (w 15) k = len+k := by
    rw [c.len]; exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.pair, src, prev, row, dest 0 (by decide), dest 8 (by decide), dest 16 (by decide),
    offset 0 (by decide), offset 1 (by decide), offset 2 (by decide), offset 3 (by decide),
    offset 4 (by decide), offset 5 (by decide), offset 6 (by decide), offset 7 (by decide),
    offset 8 (by decide), c.len, c.width, c.last]
  refine Link.Reaches.load (fun k lo hi => stack k (by unfold q at lo; omega)
    (by unfold q at hi; omega)) size ?_
  refine Link.Reaches.load (fun k lo hi => stack k (by unfold q at lo; omega)
    (by unfold q at hi; omega)) addr ?_
  iterate 12 refine Link.Reaches.store rfl ?_
  by_cases last : i+1 = n
  · rw [if_neg (by unfold len; omega), if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (by unfold len; omega), if_pos last]
  exact Link.Reaches.tail _ _ _ _

end Digest

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
