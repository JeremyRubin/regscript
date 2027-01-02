import WalkSliceInfer

/-! Two bytes suffice for each compact mode. A skipped instruction
  writes the decoded fields only into the walker's scratch space. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Slice

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site take fuel ptr : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {f x b : UInt8}

private theorem Reader.saveBits (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+78) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24) (one : w 11 = rv.plus 0 1) (raw : List UInt8) :
    OperandStep text domain s v pc p len m (some (.op raw bs)) := by
  let t := finishBits rv w
  let z1 := storeLE a 4 (base v+24) (rv.low (w 14))
  let z2 := storeLE z1 4 (base v+28) (rv.low (w 12))
  let z3 := storeLE z2 4 (base v+32) (rv.low (t 13))
  let z4 := storeLE z3 1 (base v+36) (rv.byte (t 10))
  let z5 := storeLE z4 1 (base v+37) (rv.byte 0)
  let z := storeLE z5 2 (base v+38) (rv.half 0)
  have addr (off : Nat) (small : off < 16) : rv.plus (w 8) off = base v+24+off := by
    rw [dst]
    exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  have next : Link.AtPC text domain s (fuel+9) (site+147) t z := by
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.compact.saveBits, addr 0 (by decide), addr 4 (by decide), addr 8 (by decide),
      addr 12 (by decide), addr 13 (by decide), addr 14 (by decide)]
    iterate 6 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have live : Nested layout domain v pc u m t z := by
    iterate 6 refine Nested.store ?_ h (layout.outer h (by decide)) _
    exact (n.write 10 _ (by decide)).write 13 _ (by decide)
  apply r.finish h next live link r.code.back
  have ok : t 11 = rv.plus 0 1 := one
  rw [ok]
  refine ⟨rfl, input.keep ?_⟩
  have := h.top
  have := h.reader
  have := h.bytes
  have := h.room
  intro i region
  dsimp only [z1,z2,z3,z4,z5,z]
  iterate 6 rw [store_outside _ _ _ _ _ (by omega)]

private theorem Reader.saveIndexed (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+166) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24) (raw : List UInt8) :
    OperandStep text domain s v pc p len m (some (.op raw bs)) := by
  let t := finishIndexed rv w
  let z1 := storeLE a 4 (base v+24) (rv.low 0)
  let z2 := storeLE z1 4 (base v+28) (rv.low (w 15))
  let z3 := storeLE z2 4 (base v+32) (rv.low (w 16))
  let z4 := storeLE z3 1 (base v+36) (rv.byte (t 10))
  let z5 := storeLE z4 1 (base v+37) (rv.byte 0)
  let z6 := storeLE z5 1 (base v+38) (rv.byte (t 11))
  let z := storeLE z6 1 (base v+39) (rv.byte (w 14))
  have addr (off : Nat) (small : off < 16) : rv.plus (w 8) off = base v+24+off := by
    rw [dst]
    exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  have next : Link.AtPC text domain s (fuel+10) (site+147) t z := by
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.compact.saveIndexed, addr 0 (by decide), addr 4 (by decide), addr 8 (by decide),
      addr 12 (by decide), addr 13 (by decide), addr 14 (by decide), addr 15 (by decide)]
    iterate 7 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have live : Nested layout domain v pc u m t z := by
    iterate 7 refine Nested.store ?_ h (layout.outer h (by decide)) _
    exact (n.write 10 _ (by decide)).write 11 _ (by decide)
  apply r.finish h next live link r.code.back
  have ok : t 11 = rv.plus 0 1 := rfl
  rw [ok]
  refine ⟨rfl, input.keep ?_⟩
  have := h.top
  have := h.reader
  have := h.bytes
  have := h.room
  intro i region
  dsimp only [z1,z2,z3,z4,z5,z6,z]
  iterate 7 rw [store_outside _ _ _ _ _ (by omega)]


private theorem Reader.runBits (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+71) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24) (raw : List UInt8) :
    OperandStep text domain s v pc p len m (some (.op raw bs)) := by
  have regs : Nested layout domain v pc u m (bitRegs rv w) a := by
    unfold bitRegs
    iterate 5 refine Nested.write ?_ _ _ (by decide)
    exact n
  have step := r.compact.bits rv w
  dsimp only at step
  split at step
  · exact r.saveBits h (hit.then_tail r.leaf.toImage (by decide) step) regs link input dst rfl raw
  have first := hit.then_tail r.leaf.toImage (by decide) step
  have last := first.then_tail r.leaf.toImage (by decide) (r.compact.single rv _)
  exact r.saveBits h last (regs.write 12 _ (by decide)) link input dst rfl raw

private theorem Reader.runIndexed (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+158) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24) (raw : List UInt8) :
    OperandStep text domain s v pc p len m (some (.op raw bs)) := by
  have regs : Nested layout domain v pc u m (indexedRegs rv w) a := by
    unfold indexedRegs
    iterate 5 refine Nested.write ?_ _ _ (by decide)
    exact n
  have step := r.compact.indexed rv w
  dsimp only at step
  split at step
  · exact r.saveIndexed h (hit.then_tail r.leaf.toImage (by decide) step) regs link input dst raw
  have first := hit.then_tail r.leaf.toImage (by decide) step
  have last := first.then_tail r.leaf.toImage (by decide) (r.compact.infer rv _)
  exact r.saveIndexed h last ((regs.write 12 _ (by decide)).write 16 _ (by decide))
    link input dst raw

private theorem Reader.unpackCompact (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+63) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24)
    (borrow : Borrowed domain (layout.bottom v+8) ptr 2 a (f::x::bs)) :
    OperandStep text domain s v pc p len m (some (.op [f,x] bs)) := by
  let t := compactRegs rv w ptr f.toNat x.toNat
  have regs : Nested layout domain v pc u m t a := by
    unfold t compactRegs
    iterate 7 refine Nested.write ?_ _ _ (by decide)
    exact n
  have next : Link.AtPC text domain s (fuel+8)
      (if rv.signedKey (t 11) < rv.signedKey 0 then site+158 else site+71) t a := by
    have := h.top
    have := h.fits 2
    have := layout.top h
    have : layout.size = 48 := rfl
    have := borrow.fits
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.compact.load, n.sp,
      show rv.plus (layout.bottom v) 8 = layout.bottom v+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load borrow.slot borrow.pointer ?_
    rw [show rv.plus ptr 0 = ptr+0 from Nat.mod_eq_of_lt (by omega),
      show rv.plus ptr 1 = ptr+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => borrow.mapped i (by omega) (by omega))
      (borrow.bytes 0 (by decide) f rfl) ?_
    refine Link.Reaches.load (fun i lo hi => borrow.mapped i (by omega) (by omega))
      (borrow.bytes 1 (by decide) x rfl) ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  split at next
  · exact r.runIndexed h next regs link input dst _
  exact r.runBits h next regs link input dst _

theorem Reader.borrowCompact (r : Reader text start site take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+58) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+518))
    (input : OperandReader (v 12) p len a bs) (dst : w 8 = base v+24)
    (rd : w 10 = v 12) (nonnull : p ≠ 0) :
    OperandStep text domain s v pc p len m (Wire.fixed 2 bs) := by
  have setup := r.compact.args rv w
  rw [Replay.direct_call r.compact.call] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m
      (put (spanArgs rv (put w 11 (rv.plus 0 2))) 1 (address (site+62))) a := by
    unfold spanArgs
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  have := layout.top h
  have := h.top
  have := h.fits 2
  have : layout.size = 48 := rfl
  have slot : rv.plus (w 2) 8 = layout.bottom v+8 := by
    rw [n.sp]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t, abi, out⟩ := args.borrow r.leaf call (next := site+62) (k := 2)
    (dst := layout.bottom v+8) rfl rd rfl slot
    (layout.inner h (by decide) (by decide)) h input nonnull (by decide) (by omega)
  have test := r.compact.test t
  rw [Wire.CPolicyFrame.fixed_prefix]
  by_cases good : 2 ≤ bs.length
  · rw [if_pos good] at out ⊢
    obtain ⟨one, live, back, rest, borrowed⟩ := out
    rw [if_neg (by omega)] at test
    have next := back.then_tail r.leaf.toImage (by decide) test
    match bs with
    | [] | [_] => simp at good
    | f::x::bs => exact r.unpackCompact h next live link rest ((abi 8 rfl).trans dst) borrowed
  rw [if_neg good] at out ⊢
  rw [if_pos out.1] at test
  have fail := out.2.then_tail r.leaf.toImage (by decide) test
  have last := fail.then_tail r.leaf.toImage (by decide) (r.code.fail rv t)
  apply r.finish h last ((args.resume abi).write 11 _ (by decide)) link r.code.back
  rw [ScanResult, put, if_pos rfl]
  decide +kernel

end Slice

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
