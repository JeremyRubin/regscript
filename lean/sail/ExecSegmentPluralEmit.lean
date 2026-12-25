import ExecSegmentPluralLength

/-! Write the pointer and length to the next descriptor, then compare the
  incremented output address to the end pointer computed before the loop. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu}
  {v w t u : Registers} {m a z : RAM} {text : List Nat}
  {start pc fuel p pool lengths arena i n k f j first : Nat}
  {b : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {sel : UInt8} {xs : Bytes} {values : List Bytes}

def SpanWrites (v : Registers) (j n : Nat) (z a : RAM) :=
  ∀ r, (r < v 12+16*j ∨ v 12+16*n ≤ r) → z r = a r

theorem SpanWrites.stable (same : SpanWrites v j n z a) (limit : n ≤ 64)
    (writes : PluralWrites v pool 0 64 a m) : PluralWrites v pool 0 64 z m :=
  fun r out row => (same r (by omega)).trans (writes r out row)

private def emitted (a : RAM) (ptr p size : Nat) :=
  storeLE (storeLE a 8 ptr p) 8 (ptr+8) size

private theorem emitted.same (a : RAM) (v : Registers) (j p size : Nat) :
    SpanWrites v j (j+1) (emitted a (v 12+16*j) p size) a := by
  intro r outside
  unfold emitted
  exact (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))

private theorem emitted.fields {q size : Nat} (ptr : p < 2^64) (len : size < 2^64) :
    readLE (emitted a q p size) 8 q = p ∧ readLE (emitted a q p size) 8 (q+8) = size := by
  unfold emitted
  exact ⟨(read_same _ _ (fun r lo hi => store_outside _ _ _ _ r (by omega))).trans
    (read_store _ _ _ _ ptr), read_store _ _ _ _ len⟩

theorem PluralCode.advance (code : PluralCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+106) w a)
    (c : Cursor domain v w pc a i n pool lengths b first f j)
    (input : PluralInput domain v m pool lengths arena banks valid)
    (ptr : w 5 = p) (size : w 6 = k) (room : p+k < 2^64)
    (cursor : first+f < 1040000) (more : j < n) (limit : n ≤ 64) :
    ∃ t z, Cursor domain v t pc z i n pool lengths b first (f+1) (j+1) ∧
      SpanWrites v j (j+1) z a ∧ readLE z 8 (v 12+16*j) = p ∧
      readLE z 8 (v 12+16*j+8) = k ∧
      Link.AtPC text domain s (fuel+5) (if j+1 = n then start+60 else start+111) t z := by
  let z := emitted a (v 12+16*j) p k
  let t := put (put w 16 (rv.plus (w 16) 16)) 11 (rv.addWord (w 11) 1)
  have unchanged : SpanWrites v j (j+1) z a := emitted.same _ _ _ _ _
  have fields : readLE z 8 (v 12+16*j) = p ∧ readLE z 8 (v 12+16*j+8) = k :=
    emitted.fields (by omega) (by omega)
  have := input.space
  have := input.above
  have pos : rv.addWord (w 11) 1 = first+(f+1) := by
    rw [c.pos]
    change sx 32 ((first+f+1)%2^32) = _
    rw [Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega), Nat.add_assoc]
  have next : rv.plus (w 16) 16 = v 12+16*(j+1)+8 := by
    rw [c.out]
    change (v 12+16*j+8+16)%2^64 = _
    omega
  have live : Live domain v t pc z i n :=
    c.toLive.keep (Preserved.trans (.put_reg _ 16 _ rfl) (.put_reg _ 11 _ rfl))
      (fun r lo hi => unchanged r (by omega))
  refine ⟨t, z, ⟨live, c.row, pos, c.offset, c.capacity, c.stride, c.table, next, c.stop⟩,
    unchanged, fields.1, fields.2, ?_⟩
  have startPtr : rv.plus (w 16) (2^64-8) = v 12+16*j := by
    rw [c.out]
    simp only [rv, add]
    omega
  have sizePtr : rv.plus (w 16) 0 = v 12+16*j+8 := by
    rw [c.out]
    exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.emit]
  dsimp only
  rw [startPtr, sizePtr]
  refine Link.Reaches.store ptr (Link.Reaches.store size ?_)
  change Link.Reaches _ (if rv.plus (w 16) 16 = w 17 then .tail (address (start+60)) t
    else .tail (address (start+111)) t) _ _
  rw [next, c.stop]
  by_cases endPos : j+1 = n
  · rw [if_pos endPos, if_pos (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg endPos, if_neg (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
