import ExecExtensionFrame
import WalkTake
import WalkByte

/-! The scanner keeps both return frames live. Its locals can change
without touching the operand bytes, cursor or either set of spills. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

structure Live (domain : Nat → Prop) (v u w : Registers) (pc p len start : Nat)
    (a m : RAM) (bs : List UInt8) : Prop where
  caller : Caller domain v pc p len
  outer : Frame domain v pc u a
  inner : ExtensionOp.Frame domain u w (start+154) a
  away : Outside v a m
  input : OperandReader (v 12) p len a bs

theorem Live.bottom (h : Live domain v u w pc p len start a m bs) :
    ExtensionOp.base u = v 2-4016 := by
  exact (congrArg (fun x => x-3904) h.outer.sp).trans (Nat.sub_sub (v 2) 112 3904)

theorem Live.sp (h : Live domain v u w pc p len start a m bs) :
    w 2 = v 2-4016 := h.inner.sp.trans h.bottom

theorem Live.enter (code : ExtensionOp.Layout (loadLinked text 0) ext)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel ext u a)
    (frame : Frame domain v pc u a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (link : u 1 = address (start+154)) :
    let t := put (put u 2 (ExtensionOp.upper u)) 2 (ExtensionOp.base u)
    let r := ExtensionOp.saved u a
    Link.AtPC text domain s (fuel+15) (ext+15) t r ∧ Live domain v u t pc p len start r m bs := by
  have := h.room
  have := frame.top
  have bottom : ExtensionOp.base u = v 2-4016 := by
    exact (congrArg (fun x => x-3904) frame.sp).trans (Nat.sub_sub (v 2) 112 3904)
  have stack : ExtensionOp.Stack domain u (start+154) := by
    obtain ⟨_, _, entry, _⟩ := hit
    refine ⟨frame.nested_fits h.fits (Restores.refl _) entry, link, by omega, ?_⟩
    exact fun i lo hi => h.stack i (by omega) (by omega)
  obtain ⟨first, inner⟩ := code.enter image hit stack
  have keep (i : Nat) (away : i < v 2-4016 ∨ u 2 ≤ i) :
      ExtensionOp.saved u a i = a i :=
    ExtensionOp.saved.keep stack.room (by omega)
  refine ⟨first, h, frame.keep (Restores.refl _) (fun i lo _ => keep i (by omega)),
    inner, fun i other cursor => (keep i (by omega)).trans (same i other cursor), ?_⟩
  have := h.bytes
  have := h.reader
  exact input.keep (fun i region => keep i (by omega))

theorem Live.finish (h : Live domain v u w pc p len start a m bs)
    (code : ExtensionOp.Layout (loadLinked text 0) ext) (exit_ : ScanExit text start)
    (hit : Link.AtPC text domain s fuel (ext+530) w a) :
    Status text domain s v pc a (stepStatus (w 10)) := by
  obtain ⟨t, kept, result, back⟩ := h.inner.finish code exit_.image hit
  have out := exit_.packed back (h.outer.keep (fun i _ q => kept i q) (fun _ _ _ => rfl))
  rw [result] at out
  exact out

theorem Live.write (h : Live domain v u w pc p len start a m bs) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ ExtensionOp.slots.map Prod.fst) :
    Live domain v u (put w i x) pc p len start a m bs :=
  { h with inner := h.inner.put i x ok }

theorem Live.keep (h : Live domain v u w pc p len start a m bs)
    (abi : Preserved w t) (input : OperandReader (v 12) p len c rest)
    (same : ∀ i, (i < v 2-4016 ∨ v 2-216 ≤ i) → (i < v 12+16 ∨ v 12+24 ≤ i) → c i = a i) :
    Live domain v u t pc p len start c m rest := by
  have := h.bottom
  have := h.caller.room
  have := h.caller.reader
  have := h.outer.top
  exact ⟨h.caller, h.outer.keep (Restores.refl _) (fun i lo hi => same i (by omega) (by omega)),
    h.inner.keep abi (fun i lo hi => same i (by omega) (by omega)),
    fun i away reader => (same i (by omega) reader).trans (h.away i away reader), input⟩

theorem Live.addr (h : Live domain v u w pc p len start a m bs) (low : pos < 3800) :
    rv.plus (w 2) pos = v 2-4016+pos := by
  have := h.caller.room
  have := h.caller.fits 2
  rw [h.sp]
  exact Nat.mod_eq_of_lt (by omega)

theorem Live.local (h : Live domain v u w pc p len start a m bs) (low : pos < 3800) :
    Mapped domain 1 (v 2-4016+pos) :=
  fun i lo hi => h.caller.stack i (by omega) (by omega)

theorem Live.store (h : Live domain v u w pc p len start a m bs) (x : Nat) (low : pos < 3800) :
    Live domain v u w pc p len start (storeLE a 1 (v 2-4016+pos) x) m bs := by
  have := h.caller.room
  have := h.caller.reader
  have := h.caller.bytes
  exact h.keep (fun _ _ => rfl)
    (h.input.keep fun i region => store_outside _ _ _ _ _ (by omega))
    (fun i away _ => store_outside _ _ _ _ _ (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
