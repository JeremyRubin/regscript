import ExecJoinRead
import VerifierOperandReader

/-! The execution branch reads the tagged selector count once,
  preserving its high bit in slot 17 until the segment reader returns. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Join

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {text : List Nat} {pc start writer byte segments fuel p len : Nat}
  {tag : UInt8} {bs : Bytes}

def readTag (v : Registers) (m : RAM) (len : Nat) (tag : UInt8) (bs : Bytes) :=
  storeLE (OperandReader.advance (v 11) len (tag::bs) 1 m) 1 (base v+17) tag.toNat

theorem readTag.keep {i : Nat} (outside : i ≠ base v+17) (cursor : i < v 11+16 ∨ v 11+24 ≤ i) :
    readTag v m len tag bs i = m i := by
  unfold readTag OperandReader.advance
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]

structure ListCall (domain : Nat → Prop) (v t : Registers) (pc start : Nat) (m : RAM) (tag : UInt8) :
    Prop extends Caller domain v t pc m where
  fits : ∀ i, t i < 2^64
  link : t 1 = address (start+148)
  state : t 10 = v 10
  reader : t 11 = v 11
  buffer : t 12 = base v+1240
  destPtr : t 13 = base v+3288
  count : t 14 = tag.toNat % 128
  slot : readLE m 1 (base v+17) = tag.toNat

structure Tagged (domain : Nat → Prop) (v t : Registers) (pc : Nat) (m : RAM) (tag : UInt8) :
    Prop extends Caller domain v t pc m where
  reader : t 18 = v 11
  count : t 10 = tag.toNat
  slot : readLE m 1 (base v+17) = tag.toNat

theorem Tagged.set (h : Tagged domain v t pc m tag) (i x : Nat) (ok : i = 11 ∨ i = 12) :
    Tagged domain v (put t i x) pc m tag := by
  rcases ok with rfl | rfl
  all_goals exact ⟨⟨h.put _ _ (by decide), h.machine, h.dest, h.table⟩, h.reader, h.count, h.slot⟩

theorem Calls.enter (code : Calls (loadLinked text 0) start byte segments writer)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+51) w m)
    (active : Caller domain v w pc m) (rd : w 18 = v 11) (execute : w 19 = 0)
    (above : v 2 ≤ v 11) (header : Mapped domain 24 (v 11))
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (tag::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) :
    let a := readTag v m len tag bs
    ∃ n t, Tagged domain v t pc a tag ∧ Link.AtPC text domain s n (start+115) t a := by
  intro a
  have := active.stack.top
  have := active.stack.fits 2
  have first := hit.then_tail leaf.toImage (by decide) (code.read rv w)
  have call := first.then_tail leaf.toImage (by decide) (Replay.direct_call code.byteCall _)
  let u := put (readerArgs rv w) 1 (address (start+55))
  have reader : u 10 = v 11 := by
    change rv.plus (w 18) 0 = _
    rw [rd]; exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have out : u 11 = base v+17 := by
    change rv.plus (w 2) 17 = _
    rw [active.sp]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨r, held, ok, back, _, slot⟩ := operand_byte (v := u) (pc := start+55) leaf call rfl
    reader out header wire input (by omega) (by omega) (by omega)
  have success := code.success r
  rw [ok, if_neg (by decide)] at success
  have step := back.then_tail leaf.toImage (by decide) success
  have frame : Frame domain v u pc m := by
    unfold u readerArgs
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have kept : Frame domain v r pc a := frame.keep held (fun i lo hi =>
    readTag.keep (by omega) (by omega))
  have machine := (held 8 rfl).trans (show u 8 = v 10 from active.machine)
  have dest := (held 9 rfl).trans (show u 9 = v 13 from active.dest)
  have table := (held 20 rfl).trans (show u 20 = base v+3288 from active.table)
  have rd' := (held 18 rfl).trans (show u 18 = v 11 from rd)
  have mode := (held 19 rfl).trans (show u 19 = 0 from execute)
  refine ⟨fuel+2+2+12+1+2, put r 10 tag.toNat, ⟨⟨kept.put 10 _ (by decide), machine, dest, table⟩,
    rd', rfl, slot⟩, ?_⟩
  apply step.then_segment leaf.toImage (by decide)
  rw [code.execute, kept.sp, show rv.plus (base v) 17 = base v+17 from Nat.mod_eq_of_lt (by omega)]
  simp only [mode, ↓reduceIte]
  exact Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega))
    slot (.tail _ _ _ _)

theorem Calls.list (code : Calls (loadLinked text 0) start byte segments writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+140) w m)
    (active : Tagged domain v w pc m tag) :
    ∃ n t, ListCall domain v t pc start m tag ∧ Link.AtPC text domain s n segments t m := by
  have := active.stack.top
  have := active.stack.fits 2
  let y := segmentArgs rv w
  have setup := hit.then_tail image (by decide) (code.parts rv w)
  let t := put y 1 (address (start+148))
  have done := setup.then_tail image (by decide) (Replay.direct_call code.listCall _)
  have final : Frame domain v t pc m := by
    unfold t y segmentArgs
    iterate 7 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨_, t, ⟨⟨final, active.machine, active.dest, active.table⟩,
    PolicyOp.Size.AtWord.fits done active.stack.fits ?_, rfl, ?_, ?_, ?_, ?_, ?_, active.slot⟩, done⟩
  · intro i other
    exact final.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
  · change rv.plus (w 8) 0 = _
    rw [active.machine]; exact Nat.mod_eq_of_lt (active.stack.fits 10)
  · change rv.plus (w 18) 0 = _
    rw [active.reader]; exact Nat.mod_eq_of_lt (active.stack.fits 11)
  · change rv.plus (w 2) 1240 = _
    rw [active.sp]; exact Nat.mod_eq_of_lt (by omega)
  · change rv.plus (rv.plus (w 2) 2047) 1241 = _
    rw [active.sp, show rv.plus (base v) 2047 = base v+2047 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  change rv.mask (w 10) 127 = _
  rw [active.count]
  exact Nat.and_two_pow_sub_one_eq_mod _ 7

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Join
