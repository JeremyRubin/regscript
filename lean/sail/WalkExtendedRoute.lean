import WalkExtendedByte

/-! The two walk-step call sites share an extension dispatcher. Its
first two tests select JOIN and SHA256STREAM by high nibble. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

def dispatched (op : Alu) (w : Registers) :=
  let t := put (put (put (put w 19 (op.plus (w 14) 0)) 9 (op.plus (w 13) 0))
    18 (op.plus (w 11) 0)) 8 (op.plus (w 10) 0)
  let t := put (put t 10 (op.right (w 12) 4)) 11 (op.plus 0 6)
  put (put t 20 (op.plus (w 2) 2047)) 20 (op.plus (op.plus (w 2) 2047) 1241)

structure Route (code : List Insn) (ext : Nat) : Prop where
  join : ∀ op w, runSegment code op 9 (ext+15) w =
    let t := dispatched op w
    if t 10 = t 11 then .tail (address (ext+44)) t else .tail (address (ext+24)) t
  stream : ∀ op w, runSegment code op 2 (ext+24) w =
    let t := put w 11 (op.plus 0 1)
    if w 10 ≠ t 11 then .tail (address (ext+53)) t else .tail (address (ext+26)) t
  test : ∀ op w, runSegment code op 3 (ext+53) w =
    let t := put (put w 11 (op.plus 0 94)) 10 (op.plus 0 0)
    if op.signedKey (t 11) < op.signedKey (w 12) then .tail (address (ext+65)) t
      else .tail (address (ext+56)) t
  tx : ∀ op w, runSegment code op 2 (ext+56) w =
    let t := put w 11 (op.plus 0 48)
    if w 12 = t 11 then .tail (address (ext+135)) t else .tail (address (ext+58)) t
  tap : ∀ op w, runSegment code op 2 (ext+58) w =
    let t := put w 11 (op.plus 0 50)
    if w 12 ≠ t 11 then .tail (address (ext+518)) t else .tail (address (ext+60)) t
  path : ∀ op w, runSegment code op 2 (ext+65) w =
    let t := put w 11 (op.plus 0 207)
    if w 12 = t 11 then .tail (address (ext+145)) t else .tail (address (ext+67)) t
  trim : ∀ op w, runSegment code op 2 (ext+67) w =
    let t := put w 11 (op.plus 0 95)
    if w 12 ≠ t 11 then .tail (address (ext+518)) t else .tail (address (ext+69)) t

def destination (b : UInt8) :=
  if hi b = 6 then 44 else if hi b = 1 then 26 else if b = 0xcf then 145
  else if b = 0x5f then 69 else if b = 0x30 then 135 else 60

/-- Both passes use the same dispatcher. Retain the original registers
so execution can also use the machine pointer and descriptor array. -/
structure Selected (domain : Nat → Prop) (v u w : Registers) (pc p len start : Nat)
    (a m : RAM) (bs : List UInt8) : Prop extends Live domain v u w pc p len start a m bs where
  reader : w 18 = v 12
  mode : w 19 = v 11
  machine : w 8 = u 10
  table : w 20 = ExtensionOp.base u+3288

theorem Selected.write (h : Selected domain v u w pc p len start a m bs) (i x : Nat)
    (ok : volatile i = true) :
    Selected domain v u (put w i x) pc p len start a m bs := by
  have ne : i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 8 ∧ i ≠ 20 := by simp [volatile] at ok; omega
  exact ⟨h.toLive.write i x (.inl ok), (if_neg (Ne.symm ne.1)).trans h.reader,
    (if_neg (Ne.symm ne.2.1)).trans h.mode, (if_neg (Ne.symm ne.2.2.1)).trans h.machine,
    (if_neg (Ne.symm ne.2.2.2)).trans h.table⟩

def callArgs (w : Registers) (mode start : Nat) :=
  put (put w 14 mode) 1 (address (start+144))

theorem Live.dispatched (h : Live domain v u w pc p len start a m bs)
    (rd : w 11 = v 12) (mode : w 14 = v 11) (machine : w 10 = u 10) :
    Selected domain v u (Extended.dispatched rv w) pc p len start a m bs := by
  have held (op : Alu) : Live domain v u (Extended.dispatched op w) pc p len start a m bs := by
    unfold Extended.dispatched
    iterate 8 refine Live.write ?_ _ _ (by decide)
    exact h
  refine ⟨held rv, ?_, ?_, ?_, ?_⟩
  · change rv.plus (w 11) 0 = v 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.caller.fits 12)
  · change rv.plus (w 14) 0 = v 11
    rw [mode]; exact Nat.mod_eq_of_lt (h.caller.fits 11)
  · change rv.plus (w 10) 0 = u 10
    rw [machine]; exact Nat.mod_eq_of_lt (h.inner.stack.fits 10)
  change rv.plus (rv.plus (w 2) 2047) 1241 = ExtensionOp.base u+3288
  have := h.inner.stack.fits 2
  have := h.inner.stack.top
  rw [h.inner.sp]
  simp only [rv, add]
  omega

theorem Shared.enter (r : Shared text start ext byte take)
    (route : Route (loadLinked text 0) ext)
    (hit : Link.AtPC text domain s fuel (start+141) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : w 11 = v 12) (selector : w 12 = kind.toNat) (dst : w 13 = k)
    (small : k < 2^64) (mode : w 8 = v 11) :
    let u := callArgs w (v 11) start
    let c := ExtensionOp.saved u a
    ∃ cost t, Selected domain v u t pc p len start c m bs ∧ t 9 = k ∧ t 12 = kind.toNat ∧
      t 10 = hi kind ∧ t 11 = 6 ∧
      Link.AtPC text domain s cost (if hi kind = 6 then ext+44 else ext+24) t c := by
  have setup := r.common.args rv w
  rw [Replay.direct_call r.common.call, mode,
    show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (h.fits 11)] at setup
  have call := hit.then_tail r.exit_.image (by decide) setup
  let arg := put (put w 14 (v 11)) 1 (address (start+144))
  have held : Frame domain v pc arg a :=
    (frame.write 14 _ (by decide)).write 1 _ (by decide)
  obtain ⟨first, live⟩ := Live.enter r.common.layout r.exit_.image call held h input same
    (start := start) rfl
  let z := put (put arg 2 (ExtensionOp.upper arg)) 2 (ExtensionOp.base arg)
  have inner : Selected domain v arg (dispatched rv z) pc p len start (ExtensionOp.saved arg a) m bs :=
    live.dispatched rd rfl rfl
  have out : rv.plus (w 13) 0 = k := by rw [dst]; exact Nat.mod_eq_of_lt small
  have tag : dispatched rv z 10 = hi kind := congrArg (fun x => rv.right x 4) selector
  refine ⟨fuel+3+15+9, _, inner, out, selector, tag, rfl, ?_⟩
  apply first.then_segment r.exit_.image (by decide)
  change Link.Reaches domain (runSegment _ rv 9 _ z) _ _
  rw [route.join]
  dsimp only
  rw [tag, show dispatched rv z 11 = 6 from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
