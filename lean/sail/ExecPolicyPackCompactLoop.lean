import ExecPolicyPackCompactCode

/-! Each iteration stores the low byte before shifting. The fixed
  end pointer is one past the requested compact payload. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy fuel p n k : Nat} {work : Work} {xs : Bytes}
  {width j : Nat}

def Encoded (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (out : Bytes) :=
  ∃ k t z, Active domain v t pc z ∧ t 13 = out.length ∧
    (∀ i, i < base v+560 ∨ base v+569 ≤ i → z i = m i) ∧
    SourceOp.Borrow domain z (base v+560) out ∧ Link.AtPC text domain s k (policy+850) t z

private structure Cursor (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (width j n : Nat) : Prop extends Active domain v w pc m where
  size : w 13 = width+1
  stop : w 12 = base v+561+width
  next : w 11 = base v+561+j
  high : w 10 = n >>> (8*j)

private theorem Code.digitStep (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+846) w m)
    (cur : Cursor domain v w pc m width j n) (before : j < width) (small : width ≤ 8) :
    let a := storeLE m 1 (base v+561+j) ((n >>> (8*j))%256)
    ∃ u, Cursor domain v u pc a width (j+1) n ∧ Link.AtPC text domain s (fuel+4)
      (if j+1 ≠ width then policy+846 else policy+850) u a := by
  have := cur.stack.top
  have := cur.stack.fits 2
  have inc : digit rv w 11 = base v+561+(j+1) := by
    change rv.plus (w 11) 1 = _
    rw [cur.next]
    exact Nat.mod_eq_of_lt (by omega)
  have high : digit rv w 10 = n >>> (8*(j+1)) := by
    change w 10 >>> 8 = _
    rw [cur.high, ← Nat.shiftRight_add, Nat.mul_add, Nat.mul_one]
  have same : Preserved w (digit rv w) :=
    Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
  refine ⟨_, ⟨cur.toActive.keep same (fun i lo hi => store_outside _ _ _ _ _ (by omega)),
    cur.size, cur.stop, inc, high⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.emit, cur.next, cur.high,
    show rv.plus (base v+561+j) 0 = base v+561+j from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  dsimp only
  rw [inc, cur.stop]
  by_cases last : j+1 = width
  · rw [if_neg (by omega), if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (by omega), if_pos last]
  exact Link.Reaches.tail _ _ _ _

private theorem Code.digits (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+846) w m)
    (cur : Cursor domain v w pc m width j n) (remaining : j+k+1 = width) (small : width ≤ 8) :
    ∃ f t a, Active domain v t pc a ∧ t 13 = width+1 ∧
      (∀ i, i < base v+561+j ∨ base v+561+width ≤ i → a i = m i) ∧
      (∀ l, j ≤ l → l < width → readLE a 1 (base v+561+l) = (n >>> (8*l))%256) ∧
      Link.AtPC text domain s f (policy+850) t a := by
  induction k generalizing j fuel w m with
  | zero =>
    obtain ⟨u, live, next⟩ := code.digitStep image hit cur (by omega) small
    rw [if_neg (by omega)] at next
    refine ⟨_, u, _, live.toActive, live.size, fun i away => store_outside _ _ _ _ _ (by omega),
      ?_, next⟩
    intro l lo hi
    have : l = j := by omega
    subst l
    exact read_store _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 256))
  | succ k ih =>
    obtain ⟨u, live, next⟩ := code.digitStep image hit cur (by omega) small
    rw [if_pos (by omega)] at next
    obtain ⟨f, t, a, held, len, same, bytes, done⟩ := ih next live (by omega)
    refine ⟨f, t, a, held, len, fun i away =>
      (same i (by omega)).trans (store_outside _ _ _ _ _ (by omega)), ?_, done⟩
    intro l lo hi
    by_cases first : l = j
    · subst l
      exact (read_same _ _ (fun i lo hi => same i (by omega))).trans
        (read_store _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 256)))
    exact bytes l (by omega) hi

theorem Code.write (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+842) w m) (active : Active domain v w pc m)
    {tag : UInt8} (size : w 13 = width+1) (first : rv.byte (w 11) = tag.toNat)
    (word : w 10 = n) (pos : 0 < width) (small : width ≤ 8) :
    Encoded text domain s v pc policy m (tag :: (VM.bigEndian n width).reverse) := by
  have := active.stack.top
  have := active.stack.fits 2
  let a := storeLE m 1 (base v+560) tag.toNat
  let u := bounds rv w
  have start : Link.AtPC text domain s (fuel+4) (policy+846) u a := by
    apply hit.then_segment image (by decide)
    rw [code.tag, active.sp, show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store first (.tail _ _ _ _)
  have same : Preserved w u := by
    unfold u bounds
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have cur : Cursor domain v u pc a width 0 n := by
    refine ⟨active.keep same (fun i lo hi => store_outside _ _ _ _ _ (by omega)), size, ?_, ?_, ?_⟩
    · change rv.plus (rv.plus (w 2) 560) (w 13) = _
      rw [active.sp, size, show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)]
      exact (Nat.mod_eq_of_lt (show base v+560+(width+1) < 2^64 by omega)).trans (by omega)
    · change rv.plus (w 2) 561 = _
      rw [active.sp]
      exact Nat.mod_eq_of_lt (by omega)
    · change w 10 = _
      simpa using word
  obtain ⟨f,t,z,held,len,keep,bytes,done⟩ := code.digits (k := width-1) image start cur (by omega) small
  have length : (tag :: (VM.bigEndian n width).reverse).length = width+1 := by simp [VM.bigEndian]
  refine ⟨f,t,z,held,len.trans length.symm,fun i gap =>
    (keep i (by omega)).trans (store_outside _ _ _ _ _ (by omega)), ⟨by omega,
      fun i lo hi => active.stack.mapped i (by omega) (by omega), ?_⟩,done⟩
  rintro (_|l) b found
  · cases found
    exact (read_same _ _ (fun i lo hi => keep i (by omega))).trans
      (read_store _ _ _ _ tag.toNat_lt)
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [length] at bound
  rw [List.getElem?_cons_succ, VM.bigEndian, ← List.map_reverse, List.reverse_reverse,
    List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_range]; omega),
    List.getElem_range] at found
  cases found
  rw [show base v+560+(l+1) = base v+561+l by omega]
  exact bytes l (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
