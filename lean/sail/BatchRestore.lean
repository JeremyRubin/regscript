import BatchScan
import Link.Effects

/-! The RESTORE header complements the routine's return mask in
the low fifteen bits before the arity check. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId

noncomputable section

def restored (op : Alu) (w : Registers) (returns mask : Nat) :=
  let u := put (put w 10 (op.signed 16 returns)) 11 mask
  put u 10 (op.xor (u 10) (u 11))

structure Restore (code : List Insn) (l : Site) : Prop where
  applyMask : ∀ op w, runSegment code op 4 (l.start+30) w =
    .read 2 (op.plus (w 26) 24) fun returns =>
    .read 8 (op.plus (w 2) 8) fun mask =>
      let u := restored op w returns mask
      .write 2 (op.plus (w 24) 1872) (op.half (u 10)) (.tail (address (l.start+34)) u)

structure Returns (domain : Nat → Prop) (v : Registers) (m : RAM)
    (d ptr returns : Nat) : Prop where
  source : Field domain v 2 (ptr+24)
  value : readLE m 2 (ptr+24) = returns
  room : d+1874 ≤ 2^64
  stack : d+1874 ≤ base v ∨ v 2 ≤ d+1872

def preserve (d : Nat) (m : RAM) (returns : Nat) :=
  storeLE m 2 (d+1872) (32767 ^^^ returns)

private theorem mask_result {x : Nat} (bound : x < 65536) :
    rv.half (rv.xor (rv.signed 16 x) 32767) = 32767 ^^^ x := by
  change (sx 16 x ^^^ 32767) % 2^16 = _
  rw [Nat.xor_mod_two_pow, Nat.xor_comm]
  have low : sx 16 x % 2^16 = x := by unfold sx; split <;> omega
  rw [low]

variable {domain : Nat → Prop} {v w : Registers} {pc d p x fuel : Nat}
  {text : List Nat} {s : Cpu} {l : Site} {m a : RAM}

theorem Returns.keep (h : Returns domain v m d p x)
    (same : ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) :
    Returns domain v a d p x :=
  { h with value := (h.source.read same).trans h.value }

theorem Restore.run (layout : Restore (loadLinked text 0) l) (image : Link.Image text)
    (start : Link.AtPC text domain s fuel (l.start+30) w a)
    (state : Active domain v pc d w a) (whereAt : w 26 = p)
    (stack : Mapped domain 176 (base v)) (r : Returns domain v a d p x) :
    ∃ u, u 26 = p ∧ Active domain v pc d u (preserve d a x) ∧
      Link.AtPC text domain s (fuel+4) (l.start+34) u (preserve d a x) := by
  let u := restored rv w x 32767
  have fixed : Fixed w u :=
    (((Fixed.refl w).put 10 _ (by decide)).put 11 _ (by decide)).put 10 _ (by decide)
  have top := state.frame.top
  rw [state.sp] at top
  refine ⟨u, whereAt, (state.move fixed).store ?_, ?_⟩
  · intro i inside
    have := r.stack
    exact store_outside _ _ _ _ _ (by omega)
  · apply start.then_segment image (k := 4) (by decide)
    have := r.source.fits
    have := r.room
    have fits : base v+8 < 2^64 := by
      have := state.frame.room
      omega
    rw [layout.applyMask, whereAt, state.sp, state.pool,
      show rv.plus p 24 = p+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt fits,
      show rv.plus d 1872 = d+1872 from Nat.mod_eq_of_lt (by omega)]
    have mask : Mapped domain 8 (base v+8) := fun i lo hi => stack i (by omega) (by omega)
    have bound : x < 65536 := by rw [← r.value]; exact read_fits _ _ _
    refine Link.Reaches.load r.source.mapped r.value ?_
    refine Link.Reaches.load mask state.mask ?_
    refine Link.Reaches.store (show rv.half (u 10) = _ from mask_result bound) ?_
    exact Link.Reaches.tail _ _ u _

theorem Returns.preserved (h : Returns domain v m d p x) :
    readLE (preserve d m x) 2 (d+1872) = 32767 ^^^ x := by
  have bound : x < 2^16 := by rw [← h.value]; exact read_fits _ _ _
  exact read_store _ _ _ _ (Nat.xor_lt_two_pow (by decide) bound)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
