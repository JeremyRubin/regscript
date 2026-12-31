import ExecSegmentPluralLength

/-! Write a pointer and a length to the slot selected before incrementing
  the descriptor count. The loop decrements the number of elements still owed. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {route : Route} {ret : Nat} {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

def SpanWrites (v : Registers) (j n : Nat) (z a : RAM) :=
  ∀ r, (r < v 12+16*j ∨ v 12+16*n ≤ r) → (r < bottom v ∨ v 2 ≤ r) → z r = a r

theorem SpanWrites.stable (same : SpanWrites v j n z a) (limit : n ≤ 64)
    (writes : PluralWrites v pool 0 64 a m) : PluralWrites v pool 0 64 z m :=
  fun r out row away => (same r (by omega) away).trans (writes r out row away)

private def emitted (a : RAM) (ptr p size : Nat) :=
  storeLE (storeLE a 8 ptr p) 8 (ptr+8) size

private theorem emitted.same (a : RAM) (v : Registers) (j p size : Nat) :
    ∀ r, (r < v 12+16*j ∨ v 12+16*(j+1) ≤ r) → emitted a (v 12+16*j) p size r = a r := by
  intro r outside
  unfold emitted
  exact (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))

private theorem emitted.fields {q size : Nat} (ptr : p < 2^64) (len : size < 2^64) :
    readLE (emitted a q p size) 8 q = p ∧ readLE (emitted a q p size) 8 (q+8) = size := by
  unfold emitted
  exact ⟨(read_same _ _ (fun r lo hi => store_outside _ _ _ _ r (by omega))).trans
    (read_store _ _ _ _ ptr), read_store _ _ _ _ len⟩

private theorem remaining (more : j < n) (limit : n ≤ 64) :
    rv.addWord (n-j) (2^64-1) = n-(j+1) := by
  have dec := (show ∀ x : Fin 64, rv.addWord (x.val+1) (2^64-1) = x.val by
    decide +kernel) ⟨n-(j+1), by omega⟩
  rw [show n-j = (n-(j+1))+1 by omega]
  exact dec

private theorem emitFields (op : Alu) (w : Registers) :
    let t := emitRegs op w
    t 5 = op.addWord (w 5) 1 ∧ t 11 = op.addWord (w 11) (2^64-1) ∧
      t 7 = op.plus (w 12) (op.left (w 7) 4) := ⟨rfl, rfl, rfl⟩

private theorem nextPos (small : first+f < 1040000) :
    rv.addWord (first+f) 1 = first+(f+1) := by
  simp only [rv, addw, sx]
  split <;> omega

private theorem offset (room : p+1032 < 2^64) (small : j < 64) :
    rv.plus p (rv.left j 4) = p+16*j := by
  simp only [rv, add, slli, Nat.shiftLeft_eq]
  omega

theorem PluralCode.advance (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+31) w (increment route v a j))
    (c : Cursor route domain v w pc ret (increment route v a j) i n pool lengths b first f j true)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (ptr : w 28 = p) (size : w 29 = k) (room : p+k < 2^64)
    (cursor : first+f < 1040000) (more : j < n) (limit : n ≤ 64) :
    ∃ t z, Cursor route domain v t pc ret z i n pool lengths b first (f+1) (j+1) false ∧
      SpanWrites v j (j+1) z a ∧ readLE z 8 (v 12+16*j) = p ∧
      readLE z 8 (v 12+16*j+8) = k ∧
      Link.AtPC text domain s (fuel+7) (if j+1 = n then start+76 else start+38) t z := by
  let z := emitted (increment route v a j) (v 12+16*j) p k
  let t := emitRegs rv w
  have unchanged := emitted.same (increment route v a j) v j p k
  have fields : readLE z 8 (v 12+16*j) = p ∧ readLE z 8 (v 12+16*j+8) = k :=
    emitted.fields (by omega) (by omega)
  have := input.space
  have := input.above
  obtain ⟨pos, left, out⟩ := emitFields rv w
  rw [c.pos, nextPos cursor] at pos
  rw [c.left, remaining more limit] at left
  rw [c.parts, c.index rfl, offset input.space (by omega)] at out
  have live : Nested route domain v t pc ret z i (j+1) := by
    refine c.toNested.keep ?_ (fun r lo hi => unchanged r (by omega))
    unfold t emitRegs
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨t, z, ⟨live, c.row, left, c.parts, c.ptr, c.offset, c.capacity, c.stride,
    c.table, pos, c.wordStride, by simp⟩, fun r region away =>
      (unchanged r region).trans (increment.outside c.stack.room away), fields.1, fields.2, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.emit]
  dsimp only
  rw [show emitRegs rv w 7 = _ from out, show emitRegs rv w 11 = _ from left,
    show rv.plus (v 12+16*j) 0 = v 12+16*j from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+16*j) 8 = v 12+16*j+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store ptr (Link.Reaches.store size ?_)
  split <;> split <;> first | omega | exact .tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
