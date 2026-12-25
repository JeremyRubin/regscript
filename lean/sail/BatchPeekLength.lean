import BatchPeekSlot

/-! A bank length comes from the external side table, the fixed row
    width, or a two-byte prefix. The payload alone is charged. -/
namespace RegScript.RV64.SailProof.Batch.Peek

open BatchId

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {l : Site} {pc pool index desc helper fuel row lengths arena first count fwd p n j : Nat}
  {d : ReleaseDirectory.Bank} {xs : Bytes}

private theorem Code.sideLength (code : Code (loadLinked text 0) l helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+28) w m)
    (live : Live domain v w pc l m pool index desc)
    (table : w 15 = lengths) (idx : w 14 = j) (ptr : w 12 = p) (small : j < 520000)
    (room : lengths+2*j+2 ≤ 2^64) (mapped : Mapped domain 2 (lengths+2*j))
    (size : readLE m 2 (lengths+2*j) = n) :
    Found text domain s v pc l helper m pool index desc p n := by
  have offset : rv.right (rv.left j 32) 31 = 2*j := by
    simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have held (alu : Alu) : Live domain v (put (side alu w) 10 n) pc l m pool index desc := by
    unfold side
    iterate 4 refine Live.temp ?_ _ _ (by decide)
    exact live
  have address (alu : Alu) :
      side alu w 14 = alu.plus (w 15) (alu.right (alu.left (w 14) 32) 31) := rfl
  refine ⟨fuel+5, _, held rv, ptr, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.table]
  dsimp only
  rw [address, table, idx, offset,
    show rv.plus lengths (2*j) = lengths+2*j from Nat.mod_eq_of_lt (by omega),
    show rv.plus (lengths+2*j) 0 = lengths+2*j from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load mapped size (Link.Reaches.tail _ _ _ _)

private theorem Code.prefixLength (code : Code (loadLinked text 0) l helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+38) w m)
    (live : Live domain v w pc l m pool index desc)
    (ptr : w 12 = p) (room : p+2 < 2^64) (mapped : Mapped domain 2 p)
    (size : readLE m 2 p = n) :
    Found text domain s v pc l helper m pool index desc (p+2) n := by
  have held (alu : Alu) (x y : Nat) : Live domain v (pair alu w x y) pc l m pool index desc := by
    unfold pair
    iterate 5 refine Live.temp ?_ _ _ (by decide)
    exact live
  have out : rv.plus (w 12) 2 = p+2 := by rw [ptr]; exact Nat.mod_eq_of_lt room
  refine ⟨fuel+5, _, held rv (readLE m 1 (p+1)) (readLE m 1 p), out,
    (SourceOp.joinedLength m p).trans size, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.inlineSize, ptr, show rv.plus p 1 = p+1 from Nat.mod_eq_of_lt (by omega),
    show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun r lo hi => mapped r (by omega) (by omega))
    (rfl : readLE m 1 (p+1) = _) (Link.Reaches.load (fun r lo hi => mapped r lo (by omega))
      (rfl : readLE m 1 p = _) (Link.Reaches.tail _ _ _ _))

private theorem Code.declared (code : Code (loadLinked text 0) l helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+35) w m)
    (live : Live domain v w pc l m pool index desc)
    (addr : w 11 = row) (data : SourceOp.Row domain m row arena d first count)
    (ptr : w 12 = p) (step : w 10 = d.stride) :
    ∃ t, Live domain v t pc l m pool index desc ∧ t 12 = p ∧ t 10 = d.stride ∧
      Link.AtPC text domain s (fuel+3) (if d.stride = d.width then helper+43 else helper+38) t m := by
  have := data.room
  have := data.limit
  have := Nat.mul_le_mul_right d.stride (show 1 ≤ d.capacity by have := data.cursor; omega)
  have width : d.width < 1024 := Nat.mod_lt _ (by decide)
  have signed : rv.signed 32 d.width = d.width := if_pos (by omega)
  have stride : rv.addWord d.stride 0 = d.stride := by
    change sx 32 ((d.stride+0)%2^32) = _
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
  have held := (live.temp 11 d.width (by decide)).temp 14 d.stride (by decide)
  refine ⟨_, held, ptr, step, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.fixed, addr, step, stride, show rv.plus row 16 = row+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.width ?_
  dsimp only
  rw [signed]
  change Link.Reaches _ (if d.stride = d.width then _ else _) _ _
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.find {machine out : Nat} (code : Code (loadLinked text 0) l helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+13) w m)
    (fields : Address domain v w pc l m pool index desc row arena lengths fwd)
    (data : SourceOp.Row domain m row arena d first count) (live : fwd < count)
    (stored : let i := Deque.index first fwd d.capacity
              SourceOp.Stored domain m machine out lengths i (SourceOp.slotPtr arena d i) d xs) :
    let i := Deque.index first fwd d.capacity
    Found text domain s v pc l helper m pool index desc
      (SourceOp.payloadPtr d lengths (SourceOp.slotPtr arena d i)) xs.length := by
  obtain ⟨_, active, addr, table, idx, step, ptr, next⟩ := code.locate image hit fields data live
  have small := SourceOp.wrapped.small data.cursor (Nat.lt_of_lt_of_le live data.live)
  dsimp only at stored ⊢
  cases stored with
  | table present room mapped size _ _ _ =>
    rw [if_neg present] at next
    rw [SourceOp.payloadPtr, if_neg (fun h => present h.1)]
    exact code.sideLength image next active table idx ptr (Nat.lt_of_lt_of_le small data.small)
      room mapped size
  | fixed absent fixed size _ _ _ =>
    rw [if_pos absent] at next
    obtain ⟨t, held, pointer, stride, endPC⟩ := code.declared image next active addr data ptr step
    rw [if_pos fixed] at endPC
    rw [SourceOp.payloadPtr, if_neg (fun h => h.2 fixed)]
    exact ⟨_, t, held, pointer, stride.trans (fixed.trans size), endPC⟩
  | prefixed absent variableWidth mapped size input _ _ =>
    rw [if_pos absent] at next
    obtain ⟨_, held, pointer, _, endPC⟩ := code.declared image next active addr data ptr step
    rw [if_neg variableWidth] at endPC
    rw [SourceOp.payloadPtr, if_pos ⟨absent,variableWidth⟩]
    have := input.room
    exact code.prefixLength image endPC held pointer (by omega) mapped size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch.Peek
