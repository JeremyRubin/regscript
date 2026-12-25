import WalkSpanIndex
import WalkSpanRanges

/-! A positive size advances the reader through the linked rs_take
  call and overwrites just the current span and cursor. -/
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

def bodyEntry (site : Nat) (w : Registers) :=
  put (routineSpanArgs rv w) 1 (address (site-42))

private theorem bodyArgs (op : Alu) (w : Registers) (link : Nat) :
    let t := put (routineSpanArgs op w) 1 link
    Restores w t ∧ t 10 = op.plus (w 2) (readerOffset op) ∧
      t 11 = w 11 ∧ t 12 = op.plus (w 18) 0 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro i ne quiet
  have free : i ≠ 10 ∧ i ≠ 12 := by simp [volatile] at quiet; omega
  simp only [routineSpanArgs, put, ne, free, ↓reduceIte]

structure SpanBounds (domain : Nat → Prop) (v : Registers) (origin len : Nat) : Prop where
  stack : Mapped domain 10088 (v 2)
  nonnull : origin ≠ 0
  endPtr : origin+len < 2^64

theorem LayoutFields.bounds (fields : LayoutFields domain v m program origin addr bytes dir) :
    SpanBounds domain v origin program.length :=
  ⟨fields.stack, fields.source.nonnull, fields.endPtr⟩

theorem BodySpans.callReader (code : BodySpans (loadLinked text 0) site take) (image : Link.Image text)
    (args : TableArgs domain v r)
    (hit : Link.AtPC text domain s fuel (site-48) w m) (index : SpanIndex v r w i j)
    (length : w 11 = n) (small : i < 255) :
    Link.AtPC text domain s (fuel+6) take (bodyEntry site w) m ∧
      Restores w (bodyEntry site w) ∧ bodyEntry site w 10 = programReader v ∧
      bodyEntry site w 11 = n ∧ bodyEntry site w 12 = row v i := by
  have := args.stack.room
  have := args.state
  have := code.room
  have call : Link.AtPC text domain s (fuel+6) take (bodyEntry site w) m := by
    apply hit.then_tail image (by decide)
    rw [code.setup, Replay.direct_call code.call, show site-44+2 = site-42 by omega]
    rfl
  have sp := (index.held 2 (by decide) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans args.sp
  obtain ⟨same, rd, count, out⟩ := bodyArgs rv w (address (site-42))
  have pointer : rv.plus (w 2) (readerOffset rv) = programReader v := by
    rw [sp, show readerOffset rv = 10064 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have destEq : rv.plus (w 18) 0 = row v i := by
    rw [index.slot]
    exact Nat.mod_eq_of_lt (by unfold row; omega)
  exact ⟨call, same, rd.trans pointer, count.trans length, out.trans destEq⟩

theorem BodySpans.borrow (code : BodySpans (loadLinked text 0) site take) (image : Link.Image text)
    (leaf : Link.Leaf text take rsTakeBytes) (args : TableArgs domain v r)
    (hit : Link.AtPC text domain s fuel (site-48) w m) (index : SpanIndex v r w i j)
    (length : w 11 = n) (small : i < 255)
    (reader : ProgramReader v m origin pos len)
    (bounds : SpanBounds domain v origin len) (valid : pos+n ≤ len) :
    ∃ t a, Link.AtPC text domain s (fuel+6+18+1) (site-54) t a ∧ SpanIndex v r t i j ∧
      Taken v m a origin pos len (row v i) n := by
  have := args.stack.room
  have := args.state
  obtain ⟨call, same, rd, count, out⟩ := code.callReader image args hit index length small
  obtain ⟨t, a, backAt, abi, one, done⟩ :=
    reader.borrow leaf call (back := site-42) rfl rd count out
      bounds.stack (by omega) bounds.nonnull bounds.endPtr
      (by unfold row; omega) (by unfold row programReader; omega) valid
  have branch := code.check t
  rw [if_pos (show t 10 ≠ 0 by omega)] at branch
  exact ⟨_, _, backAt.then_tail image (by decide) branch,
    index.after (fun k ne quiet => (abi k quiet).trans (same k ne quiet)), done⟩

theorem BodySpans.width (code : BodySpans (loadLinked text 0) site take) (image : Link.Image text)
    (args : TableArgs domain v r) (hit : Link.AtPC text domain s fuel (site-50) w m)
    (index : SpanIndex v r w i j) (small : i < 255) (map : Mapped domain 10088 (v 2))
    (length : readLE m 8 (row v i+8) = n) :
    Link.AtPC text domain s (fuel+2) (if n = 0 then site-61 else site-48) (put w 11 n) m := by
  have := args.stack.room
  have := args.state
  apply hit.then_segment image (by decide)
  rw [code.read, index.slot, show rv.plus (row v i) 8 = row v i+8 from
    Nat.mod_eq_of_lt (by unfold row; omega)]
  refine Link.Reaches.load ?_ length ?_
  · intro k lo hi
    unfold row at lo hi
    exact map k (by omega) (by omega)
  split <;> exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
