import WalkTruthSource

/-! Link rs_source's return to branchTruth. The caller reloads
  the deque pointer after the output stores and reads the span
  relative to the restored stack pointer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}
variable {ord : Option Nat} {value : Option (List UInt8)} {d : Nat}
variable {ptr pool : Nat}

def Evaluated (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc : Nat)
    (u : Registers) (m : RAM) (start n pos mid stop : Nat) (answer : Option Bool) :=
  ∃ a w, Nested layout domain v pc u m w a ∧ readLE a 8 (v 12+16) = pos ∧
    (answer ≠ none → Target v w n mid stop) ∧
    Decision text domain s w a start answer

theorem TruthCode.restore (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+629) t a)
    (live : Nested layout domain v pc u m t a) (saved : Preserved w t)
    (call : SourceCall v w start n mid stop sel) (stack : Stack domain v) (small : n < 36)
    (field : Mapped domain 8 (v 10+352)) (value : readLE a 8 (v 10+352) = pool)
    (deque : pool ≠ 0) :
    ∃ r, Nested layout domain v pc u m r a ∧ Target v r n mid stop ∧ r 18 = sel.toNat ∧
      Link.AtPC text domain s (fuel+4) (start+633) r a := by
  let r := put (readerRegs rv t) 10 pool
  have := stack.room
  have bound : v 10+360 ≤ 2^64 := call.machine ▸ call.abi.machine
  have machine := (saved 19 rfl).trans call.savedMachine
  have reader := (saved 21 rfl).trans call.savedReader
  have slot := (saved 20 rfl).trans call.savedSlot
  refine ⟨r, ?_, ⟨?_, ?_, (saved 8 rfl).trans call.splitPC, (saved 9 rfl).trans call.resume⟩,
    (saved 18 rfl).trans call.savedSelector, ?_⟩
  · unfold r readerRegs
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact live
  · change rv.plus (t 21) 0 = _
    rw [reader]; exact Nat.mod_eq_of_lt (by omega)
  · change rv.plus (t 20) 0 = _
    rw [slot]; exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.deque, machine,
    show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load field value ?_
  dsimp only
  rw [if_neg deque]
  exact Link.Reaches.tail _ _ _ _

theorem TruthCode.returned (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (live : Nested layout domain v pc u m w a) (h : Caller domain v pc p len)
    (cursor : readLE a 8 (v 12+16) = pos)
    (call : SourceCall v w start n mid stop sel) (stack : Stack domain v) (small : n < 36)
    (data : SourceOp.Inputs domain w a ord)
    (back : SourceOp.Back text domain s w (start+628) 1 (SourceOp.output w ptr bs.length a))
    (borrow : SourceOp.Borrow domain (SourceOp.output w ptr bs.length a) ptr bs) :
    Evaluated text domain s v pc u m start n pos mid stop (ReleaseControl.branchTruth sel bs) := by
  let z := SourceOp.output w ptr bs.length a
  obtain ⟨_, t, saved, one, hit⟩ := back
  have step := code.success t
  rw [one, if_neg (by decide)] at step
  have after := (call.stored live h ptr bs.length).resume saved
  have mapped : Mapped domain 8 (v 10+352) := by
    rw [← call.machine]
    exact fun k lo hi => data.machine k (by omega) (by omega)
  have pool : readLE z 8 (v 10+352) = readLE a 8 (w 10+352) := by
    have := data.away
    rw [← call.machine]
    exact read_same _ _ (fun k lo hi => SourceOp.output.keep (by omega))
  obtain ⟨r, held, fields, selector, done⟩ :=
    code.restore image (hit.then_tail image (by decide) step) after saved
      call stack small mapped pool data.deque
  have below := layout.below h
  have top := layout.top h
  change layout.bottom v+80 = base v at top
  have := h.top
  have := h.fits 2
  have := h.room
  have room := borrow.room
  obtain ⟨pt, size⟩ := SourceOp.output.fields (v := w) (m := a)
    (p := ptr) (len := bs.length) (by omega) (by omega)
  rw [call.out] at pt size
  rw [Nat.add_assoc (layout.bottom v)] at size
  have kept : readLE z 8 (v 12+16) = pos := by
    have := h.reader
    refine (read_same _ _ ?_).trans cursor
    intro k lo hi
    exact SourceOp.output.keep (by rw [call.out]; omega)
  refine ⟨z, r, held, kept, fun _ => fields, code.test image done borrow ?_ ?_ ?_ ?_ selector⟩
  · rw [held.sp]; omega
  · rw [held.sp]
    exact fun k lo hi => h.stack k (by omega) (by omega)
  · rw [held.sp]; exact pt
  rw [held.sp]
  exact size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
