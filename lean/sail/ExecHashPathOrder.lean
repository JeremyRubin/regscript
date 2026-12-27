import ExecHashPathLevel

/-! Read the current sibling by offset and place both child spans in
  index order. The branch depends on the index before the parent shift. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM} {text : List Nat}
  {pc start fuel index width size depth h sibs node : Nat}

private def pathPair (m : RAM) (p q node sibling size : Nat) :=
  let a := storeLE (storeLE m 8 p node) 8 (p+8) size
  storeLE (storeLE a 8 q sibling) 8 (q+8) size

private theorem pathPair.words (m : RAM) (p q : Nat) {sibling : Nat}
    (apart : p+16 ≤ q ∨ q+16 ≤ p)
    (nodeFits : node < 2^64) (sibFits : sibling < 2^64) (sizeFits : size < 2^64) :
    let a := pathPair m p q node sibling size
    readLE a 8 p = node ∧ readLE a 8 (p+8) = size ∧
    readLE a 8 q = sibling ∧ readLE a 8 (q+8) = size := by
  dsimp only [pathPair]
  refine ⟨?_,?_,?_,?_⟩
  · iterate 3 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ 8 p node nodeFits
  · iterate 2 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ 8 (p+8) size sizeFits
  · exact (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans
      (read_store _ 8 q sibling sibFits)
  exact read_store _ 8 (q+8) size sizeFits

private theorem pathPair.keep {p q i sibling : Nat}
    (first : i < p ∨ p+16 ≤ i) (second : i < q ∨ q+16 ≤ i) :
    pathPair m p q node sibling size i = m i := by
  unfold pathPair
  iterate 4 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  rfl

private theorem PathLevel.ordered (live : PathLevel domain v w pc m index width size depth h)
    (kept : Preserved w t)
    (same : ∀ i, i < base v+232 ∨ base v+264 ≤ i → a i = m i) :
    PathLevel domain v t pc a index width size depth h :=
  live.restore (live.toFrame.keep kept (fun i lo hi => same i (by omega)))
    (fun i _ _ => kept i) (kept 22 rfl)

private theorem PathLoopCode.selectSibling (code : PathLoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+376) w m)
    (live : PathLevel domain v w pc m index width size depth (h+1))
    (ptr : readLE m 8 (base v+104) = sibs)
    (inside : h < depth) (levels : depth ≤ 127) (room : sibs+depth*size < 2^64) :
    ∃ t, PathLevel domain v t pc m index width size depth (h+1) ∧ t 10 = sibs+h*size ∧
      Link.AtPC text domain s (fuel+6) (if index%2 = 0 then start+382 else start+390) t m := by
  have := live.stack.top
  have := live.stack.fits 2
  have := Nat.mul_le_mul_right size (Nat.le_of_lt inside)
  have regs (op : Alu) :
      let t := pathSibling op w sibs
      t 10 = op.plus sibs (op.mul (op.plus (w 26) (2^64-1)) (w 18)) ∧
      t 12 = op.mask (w 19) 1 := ⟨rfl,rfl⟩
  obtain ⟨pointer,bit⟩ := regs rv
  have previous : rv.plus (h+1) (2^64-1) = h := by simp only [rv,add]; omega
  rw [live.height,live.len,previous,
    show rv.mul h size = h*size from Nat.mod_eq_of_lt (by omega),
    show rv.plus sibs (h*size) = sibs+h*size from Nat.mod_eq_of_lt (by omega)] at pointer
  rw [live.idx,show rv.mask index 1 = index%2 from Nat.and_two_pow_sub_one_eq_mod _ 1] at bit
  have kept : Preserved w (pathSibling rv w sibs) := by
    unfold pathSibling
    iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨_,live.ordered kept (fun _ _ => rfl),pointer,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.sibling,live.sp,show rv.plus (base v) 104 = base v+104 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) ptr ?_
  dsimp only
  rw [bit]
  simp only [ne_eq,ite_not]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem PathLoopCode.order (code : PathLoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+376) w m)
    (live : PathLevel domain v w pc m index width size depth (h+1))
    (ptr : readLE m 8 (base v+104) = sibs) (seed : readLE m 8 (base v+120) = node)
    (length : readLE m 8 (base v+128) = size)
    (inside : h < depth) (levels : depth ≤ 127) (bound : size ≤ 32)
    (room : sibs+depth*size < 2^64) :
    ∃ n t a, PathLevel domain v t pc a index width size depth (h+1) ∧
      (∀ i, i < base v+232 ∨ base v+264 ≤ i → a i = m i) ∧
      readLE a 8 (base v+232) = (if index%2 = 0 then node else sibs+h*size) ∧
      readLE a 8 (base v+240) = size ∧
      readLE a 8 (base v+248) = (if index%2 = 0 then sibs+h*size else node) ∧
      readLE a 8 (base v+256) = size ∧ Link.AtPC text domain s n (start+396) t a := by
  obtain ⟨t,active,sibling,step⟩ := code.selectSibling image hit live ptr inside levels room
  have := live.stack.top
  have := live.stack.fits 2
  have := Nat.mul_le_mul_right size (Nat.le_of_lt inside)
  have fits : node < 2^64 := by rw [← seed]; exact read_fits _ _ _
  have small : sibs+h*size < 2^64 := by omega
  have add (off : Nat) (ok : off < 1328) : rv.plus (base v) off = base v+off :=
    Nat.mod_eq_of_lt (by omega)
  have word (off : Nat) (ok : off+8 ≤ 1328) : Mapped domain 8 (base v+off) :=
    fun i lo hi => live.stack.mapped i (by omega) (by omega)
  by_cases even : index%2 = 0
  · rw [if_pos even] at step
    simp only [if_pos even]
    let a := pathPair m (base v+232) (base v+248) node (sibs+h*size) size
    have same (i : Nat) (away : i < base v+232 ∨ base v+264 ≤ i) : a i = m i :=
      pathPair.keep (by omega) (by omega)
    obtain ⟨left,leftLen,right,rightLen⟩ := pathPair.words m (base v+232) (base v+248)
      (size := size) (by omega) fits small (by omega)
    let u := put (put (put t 11 node) 12 size) 13 (base v+232)
    have kept : Preserved t u :=
      ((Preserved.put_reg _ _ _ rfl).trans (.put_reg _ _ _ rfl)).trans (.put_reg _ _ _ rfl)
    refine ⟨fuel+6+8,u,a,active.ordered kept same,same,left,leftLen,right,rightLen,?_⟩
    apply step.then_segment image (by decide)
    rw [code.left,active.sp,active.len,sibling,add 120 (by decide),add 128 (by decide),
      add 232 (by decide),add 248 (by decide),add 256 (by decide)]
    refine Link.Reaches.load (word 120 (by decide)) seed (.load (word 128 (by decide)) length ?_)
    dsimp only
    rw [show rv.plus (base v+232) 0 = base v+232 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v+232) 8 = base v+240 from Nat.mod_eq_of_lt (by omega)]
    iterate 4 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg even] at step
  simp only [if_neg even]
  let a := pathPair m (base v+248) (base v+232) node (sibs+h*size) size
  have same (i : Nat) (away : i < base v+232 ∨ base v+264 ≤ i) : a i = m i :=
    pathPair.keep (by omega) (by omega)
  obtain ⟨right,rightLen,left,leftLen⟩ := pathPair.words m (base v+248) (base v+232)
    (size := size) (by omega) fits small (by omega)
  let u := put (put t 11 node) 12 size
  have kept : Preserved t u := (Preserved.put_reg _ _ _ rfl).trans (.put_reg _ _ _ rfl)
  refine ⟨fuel+6+6,u,a,active.ordered kept same,same,left,leftLen,right,rightLen,?_⟩
  apply step.then_segment image (by decide)
  rw [code.right,active.sp,active.len,active.sibling,sibling,add 120 (by decide),
    add 128 (by decide),add 232 (by decide),add 240 (by decide),
    show rv.plus (base v+248) 0 = base v+248 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v+248) 8 = base v+256 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (word 120 (by decide)) seed (.load (word 128 (by decide)) length ?_)
  iterate 4 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
