import ExecReadStreamTake
import ExecDigitsWrite

/-! A zero or out-of-bounds READ takes the base failure return,
  leaving the stream untouched. Otherwise the shared writer borrows
  exactly the consumed prefix. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace ReadStream

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel take writer p pos left width : Nat}
  {n : UInt8} {stream : List UInt8}

private theorem output (code : ReadStream (loadLinked text 0) start take)
    (image : Link.Image text) (writerCode : DigitsWrite (loadLinked text 0) start writer)
    (hit : Link.AtPC text domain s fuel (start+114) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (pointer : readLE m 8 (base v+528) = p) (size : readLE m 8 (base v+536) = stream.length)
    (value : SourceOp.Borrow domain m p stream) :
    ∃ u, Write text domain s v u pc writer (start+737) m p stream := by
  have := active.stack.top
  have := active.stack.fits 2
  have next : Link.AtPC text domain s (fuel+3) (start+733) (put (put w 12 p) 13 stream.length) m := by
    apply hit.then_segment image (by decide)
    rw [code.span, active.sp,
      show rv.plus (base v) 528 = base v+528 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 536 = base v+536 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) pointer ?_
    exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) size
      (Link.Reaches.tail _ _ _ _)
  exact writerCode.prepare image next
    ((active.temp 12 p (by decide)).temp 13 stream.length (by decide)).writer rfl rfl value

private theorem borrowedPrefix (payload : SourceOp.Borrow domain m (p+pos) stream)
    (away : ∀ i, p+pos ≤ i → i < p+pos+stream.length →
      (i < base v ∨ v 2 ≤ i) ∧ (i < v 10 ∨ v 10+352 ≤ i))
    (top : base v+1648 = v 2) :
    SourceOp.Borrow domain (after v m p pos width stream.length) (p+pos) (stream.take width) := by
  have taken : SourceOp.Borrow domain m (p+pos) (stream.take width) := by
    have := payload.room
    refine ⟨by rw [List.length_take]; omega,
      fun i lo hi => payload.mapped i lo (by rw [List.length_take] at hi; omega), ?_⟩
    intro i b found
    have := (List.getElem?_eq_some_iff.mp found).choose
    rw [List.length_take] at this
    rw [List.getElem?_take, if_pos (by omega)] at found
    exact payload.bytes _ _ found
  apply taken.keep
  intro i lo hi
  rw [List.length_take] at hi
  obtain ⟨stack, machine⟩ := away i lo (by omega)
  exact outside i (by omega) (by omega)

theorem run (code : ReadStream (loadLinked text 0) start take)
    (layout : Layout (loadLinked text 0) start) (leaf : Link.Leaf text take rsTakeBytes)
    (writerCode : DigitsWrite (loadLinked text 0) start writer)
    (hit : Link.AtPC text domain s fuel (start+107) w m)
    (active : ByteCaller domain v w pc m) (zero : w 10 = 0)
    (sizeByte : readLE m 1 (base v+8) = n.toNat) (mapped : Mapped domain 1648 (base v))
    (header : Mapped domain 24 (v 10+40)) (room : v 10+352 ≤ 2^64) (above : v 2 ≤ v 10)
    (pointer : readLE m 8 (v 10+40) = p)
    (length : readLE m 8 (v 10+48) = pos+stream.length) (idx : readLE m 8 (v 10+56) = pos)
    (nonnull : stream ≠ [] → p ≠ 0) (payload : SourceOp.Borrow domain m (p+pos) stream)
    (away : ∀ i, p+pos ≤ i → i < p+pos+stream.length →
      (i < base v ∨ v 2 ≤ i) ∧ (i < v 10 ∨ v 10+352 ≤ i)) :
    if n.toNat = 0 ∨ stream.length < n.toNat then PolicyOp.Answer text domain s v pc m false
    else ∃ u, Write text domain s v u pc writer (start+737)
      (after v m p pos n.toNat stream.length) (p+pos) (stream.take n.toNat) := by
  have image := leaf.toImage
  have first := code.test image hit active mapped sizeByte
  have live := active.temp 11 n.toNat (by decide)
  by_cases empty : n.toNat = 0
  · rw [if_pos empty] at first
    rw [if_pos (.inl empty)]
    exact live.failed layout image first zero
  rw [if_neg empty] at first
  obtain ⟨u, k, caller, status, back⟩ := code.invoke leaf first live
    (width := n.toNat) rfl header room above pointer length idx
  have test := code.status u
  by_cases fits : n.toNat ≤ stream.length
  · rw [if_pos fits] at status
    rw [if_neg (by omega)] at test
    rw [if_neg (by omega)]
    have := active.stack.top
    have valid : pos+stream.length < 2^64 := length ▸ read_fits m 8 _
    have fields := Take.span (rd := v 10+40) (dst := base v+528) m p valid fits (by omega)
      (Or.inl (by omega))
    have nonzero : p ≠ 0 := nonnull (by intro eq; rw [eq, List.length_nil] at fits; omega)
    have := payload.room
    rw [RVReader.borrowed, if_neg nonzero, Nat.mod_eq_of_lt (by omega)] at fields
    exact code.output image writerCode (back.then_tail image (by decide) test) caller mapped fields.1
      (by rw [List.length_take, Nat.min_eq_left fits]; exact fields.2)
      (borrowedPrefix payload away active.stack.top)
  rw [if_neg fits] at status
  rw [if_pos status] at test
  rw [if_pos (by omega)]
  have failed := caller.failed layout image (back.then_tail image (by decide) test) status
  rwa [after, Take.after, if_neg fits] at failed

end ReadStream

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
