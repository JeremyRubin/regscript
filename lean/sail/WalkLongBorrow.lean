import WalkLongOutput

/-! Both four-byte paths use the same span slot. Keep the physical
  pointer so later stores can be proved disjoint from the operand. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace LongSlice

open Slice

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site take fuel ptr : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {f x b d k : UInt8}

theorem Long.span {back next : Nat} (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel take w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+292))
    (input : OperandReader (v 12) p len a bs) (nonnull : p ≠ 0)
    (ret : w 1 = address back) (dst : w 8 = base v+24)
    (rd : w 10 = v 12) (size : w 11 = 4) (output : w 12 = layout.bottom v+8)
    (test : ∀ t, runSegment (loadLinked text 0) rv 1 back t =
      if t 10 = 0 then .tail (address (site+104)) t else .tail (address next) t) :
    if 4 ≤ bs.length then
      ∃ cost t z, Nested layout domain v pc u m t z ∧ t 8 = base v+24 ∧ t 9 = w 9 ∧
        OperandReader (v 12) p len z (bs.drop 4) ∧
        Borrowed domain (layout.bottom v+8) (p+(len-bs.length)) 4 z bs ∧
        Link.AtPC text domain s cost next t z
    else OperandStep text domain s v pc p len m none := by
  obtain ⟨t, abi, out⟩ := n.borrow r.reader.leaf hit ret rd size output
    (layout.inner h (by decide) (by decide)) h input nonnull (by decide) (by omega)
  have branch := test t
  by_cases ok : 4 ≤ bs.length
  · rw [if_pos ok] at out ⊢
    obtain ⟨one, live, back, rest, borrowed⟩ := out
    rw [if_neg (by omega)] at branch
    exact ⟨_, t, _, live, (abi 8 rfl).trans dst, abi 9 rfl, rest, borrowed,
      back.then_tail r.reader.leaf.toImage (by decide) branch⟩
  rw [if_neg ok] at out ⊢
  rw [if_pos out.1] at branch
  have fail := out.2.then_tail r.reader.leaf.toImage (by decide) branch
  have last := fail.then_tail r.reader.leaf.toImage (by decide) (r.reader.code.fail rv t)
  apply r.reader.finish h last ((n.resume abi).write 11 _ (by decide)) link r.entry.back
  rw [ScanResult, put, if_pos rfl]
  decide +kernel

theorem slotAddress (h : Caller domain v pc p len)
    (n : Nested layout domain v pc u m w a) :
    rv.plus (w 2) 8 = layout.bottom v+8 := by
  have := layout.top h
  have := h.top
  have := h.fits 2
  have : layout.size = 48 := rfl
  rw [n.sp]; exact Nat.mod_eq_of_lt (by omega)

private theorem Long.load (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+14) w a)
    (n : Nested layout domain v pc u m w a)
    (borrow : Borrowed domain (layout.bottom v+8) ptr 4 a (f::x::b::d::bs)) :
    Link.AtPC text domain s (fuel+8) (site+22)
      (fields rv w ptr f.toNat x.toNat b.toNat d.toNat) a := by
  have := borrow.fits
  have addr (i : Nat) (low : i < 4) : rv.plus ptr i = ptr + i :=
    Nat.mod_eq_of_lt (by omega)
  have mapped (i : Nat) (low : i < 4) : Mapped domain 1 (ptr + i) :=
    fun j lo hi => borrow.mapped j (by omega) (by omega)
  apply hit.then_segment r.reader.leaf.toImage (by decide)
  rw [r.program.load, slotAddress h n]
  refine Link.Reaches.load borrow.slot borrow.pointer ?_
  rw [addr 0 (by decide), addr 1 (by decide), addr 2 (by decide), addr 3 (by decide)]
  refine Link.Reaches.load (mapped 0 (by decide)) (borrow.bytes 0 (by decide) f rfl) ?_
  refine Link.Reaches.load (mapped 1 (by decide)) (borrow.bytes 1 (by decide) x rfl) ?_
  refine Link.Reaches.load (mapped 2 (by decide)) (borrow.bytes 2 (by decide) b rfl) ?_
  refine Link.Reaches.load (mapped 3 (by decide)) (borrow.bytes 3 (by decide) d rfl) ?_
  exact Link.Reaches.tail _ _ _ _

theorem Long.programScan (r : Long text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+9) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+292))
    (input : OperandReader (v 12) p len a bs) (nonnull : p ≠ 0)
    (dst : w 8 = base v+24) (rd : w 10 = v 12) (indexed : Bool) :
    OperandStep text domain s v pc p len m
      (ReleaseSliceFields.frame (.program indexed) [k] bs) := by
  have setup := r.program.args rv w
  rw [Replay.direct_call r.program.call] at setup
  have call := hit.then_tail r.reader.leaf.toImage (by decide) setup
  have args := ((n.write 11 (rv.plus 0 4) (by decide)).write 12 (rv.plus (w 2) 8)
    (by decide)).write 1 (address (site+13)) (by decide)
  have out := r.span h call args link input nonnull (back := site+13) (next := site+14) rfl
    dst rd rfl (slotAddress h n) r.program.test
  by_cases good : 4 ≤ bs.length
  · rw [if_pos good] at out
    obtain ⟨_, t, z, live, write, _, rest, borrow, ready⟩ := out
    match bs with
    | [] | [_] | [_,_] | [_,_,_] => simp at good
    | f::x::b::d::bs =>
      have next := r.load h ready live borrow
      have regs (op : Alu) (addr : Nat) :
          Nested layout domain v pc u m (fields op t addr f.toNat x.toNat b.toNat d.toNat) z := by
        unfold fields
        iterate 8 refine Nested.write ?_ _ _ (by decide)
        exact live
      exact r.decodeProgram h next (regs rv _) link rest write rfl rfl rfl
  rw [if_neg good] at out
  rw [ReleaseSliceFields.scan_eq, if_neg (show ¬ ReleaseSliceFields.size (.program indexed) ≤
    bs.length from good)]
  exact out

end LongSlice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
