import WalkSpanMain

/-! The physical index starts at UINT32_MAX. On the first iteration
  it cannot be used. Subsequent aliases mask off the high bits and
  multiply the preceding row number by 32. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open NanoBase.DirectorySpans

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}
variable {program : List UInt8} {cost size key value : Nat}
variable {take pos len dest back : Nat}
variable {sizes : List Nat} {spans : List Span} {span last : Span} {prior : Option Span}

structure SpanIndex (v r w : Registers) (i n : Nat) : Prop where
  held : Steady r w
  len : w 9 = r 9
  table : w 21 = v 2+24
  slot : w 18 = row v i
  previous : w 22 = 2^32-1 + i
  count : w 19 = n

theorem SpanIndex.after (index : SpanIndex v r w i n) (saved : Restores w t) :
    SpanIndex v r t i n :=
  ⟨index.held.after saved, (saved 9 (by decide) rfl).trans index.len,
    (saved 21 (by decide) rfl).trans index.table, (saved 18 (by decide) rfl).trans index.slot,
    (saved 22 (by decide) rfl).trans index.previous, (saved 19 (by decide) rfl).trans index.count⟩

theorem SpanIndex.set (index : SpanIndex v r w i n) (reg value : Nat) (free : volatile reg = true) :
    SpanIndex v r (put w reg value) i n :=
  index.after fun k _ quiet => Preserved.put_reg w reg value free k quiet

theorem SpanIndex.readerSlot (index : SpanIndex v r w (i+1) n) (args : TableArgs domain v r)
    (small : i < 255) : previousRow rv w 10 = row v i := by
  have := args.stack.room
  have := args.state
  have scale : rv.right (rv.left (2^32-1+(i+1)) 32) 27 = 32 * i := by
    change (((2^32-1+(i+1)) <<< 32) % 2^64) >>> 27 = _
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have value (op : Alu) : previousRow op w 10 =
      op.plus (w 21) (op.right (op.left (w 22) 32) 27) := rfl
  rw [value, index.previous, scale, index.table]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bumped (op : Alu) (index : SpanIndex v r w i (n+1))
    (slot : op.plus (w 18) 32 = row v (i+1))
    (prev : op.plus (w 22) 1 = 2^32-1+(i+1))
    (count : op.plus (w 19) (2^64-1) = n) :
    SpanIndex v r (incrementRow op w) (i+1) n := by
  refine ⟨?_, index.len, index.table, slot, prev, count⟩
  unfold incrementRow
  iterate 3 refine Steady.write ?_ _ _ (by decide)
  exact index.held

theorem SpanIndex.bump (index : SpanIndex v r w i (n+1)) (args : TableArgs domain v r)
    (small : i+n+1 ≤ 255) : SpanIndex v r (incrementRow rv w) (i+1) n := by
  have := args.stack.room
  have := args.state
  have count : rv.plus (w 19) (2^64-1) = n := by
    rw [index.count]
    change (n+1+(2^64-1)) % 2^64 = n
    omega
  have slot : rv.plus (w 18) 32 = row v (i+1) := by
    rw [index.slot, row_succ]
    exact Nat.mod_eq_of_lt (by unfold row; omega)
  have prev : rv.plus (w 22) 1 = 2^32-1+(i+1) := by
    rw [index.previous]
    exact (Nat.mod_eq_of_lt (show 2^32-1 + i+1 < 2^64 by omega)).trans (by omega)
  exact bumped rv index slot prev count

theorem BodySpans.startLoop (code : BodySpans (loadLinked text 0) site take)
    (image : Link.Image text) (args : TableArgs domain v r)
    (hit : Link.AtPC text domain s fuel (site-66) r m) (count : r 19 = n) :
    Link.AtPC text domain s (fuel+5) (site-50) (rangeInit rv r) m ∧
      SpanIndex v r (rangeInit rv r) 0 n := by
  have := args.stack.room
  have := args.state
  have addr : rv.plus (r 2) 24 = v 2+24 := by
    rw [args.sp]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hit.then_tail image (by decide) (code.init rv r), ?_, rfl, addr, addr, rfl, count⟩
  unfold rangeInit
  iterate 4 refine Steady.write ?_ _ _ (by decide)
  exact fun _ _ _ _ _ _ _ _ => rfl

theorem BodySpans.bump (code : BodySpans (loadLinked text 0) site take)
    (image : Link.Image text) (args : TableArgs domain v r)
    (hit : Link.AtPC text domain s fuel (site-54) w m)
    (index : SpanIndex v r w i (n+1)) (small : i+n+1 ≤ 255) :
    Link.AtPC text domain s (fuel+4) (if n = 0 then site-40 else site-50)
      (incrementRow rv w) m ∧ SpanIndex v r (incrementRow rv w) (i+1) n := by
  have next := index.bump args small
  have branch := code.next rv w
  dsimp only at branch
  rw [next.count] at branch
  refine ⟨?_, next⟩
  split at branch <;> rename_i h <;> simp only [h, ↓reduceIte] <;>
    exact hit.then_tail image (by decide) branch

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
