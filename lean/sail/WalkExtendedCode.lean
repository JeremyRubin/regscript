import WalkExtendedFrame

/-! Shared extension calls, byte reads and fixed-size skips. A failed
byte read either preserves the zero status or branches through the
explicit zero return used by the stream decoder. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

def loadArgs (op : Alu) (w : Registers) (pos : Nat) :=
  put (put w 11 (op.plus (w 2) pos)) 10 (op.plus (w 18) 0)

structure ByteCall (code : List Insn) (byte site pos fail : Nat) : Prop where
  setup : ∀ op w, runSegment code op 4 site w =
    runSegment code op 2 (site+2) (loadArgs op w pos)
  call : Replay.callTarget code (site+2) = some (address byte)
  test : ∀ w, runSegment code rv 1 (site+4) w =
    if w 10 = 0 then .tail (address fail) w else .tail (address (site+5)) w

def directArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 12) 0)) 12 (op.plus (w 14) 0)

def policyArgs (op : Alu) (w : Registers) :=
  put (put (put w 10 (op.plus (w 19) 0)) 11 (op.plus (w 18) 0)) 13 (op.plus (w 9) 0)

structure Common (code : List Insn) (start ext byte take : Nat) : Prop where
  layout : ExtensionOp.Layout code ext
  direct : ∀ op w, runSegment code op 2 (start+139) w =
    .tail (address (start+141)) (directArgs op w)
  policy : ∀ op w, runSegment code op 4 (start+249) w =
    .tail (address (start+141)) (policyArgs op w)
  args : ∀ op w, runSegment code op 3 (start+141) w =
    runSegment code op 2 (start+142) (put w 14 (op.plus (w 8) 0))
  call : Replay.callTarget code (start+142) = some (address ext)
  zero : ∀ op w, runSegment code op 1 (ext+501) w =
    .tail (address (ext+502)) (put w 10 (op.plus 0 0))
  skip : ∀ op w, runSegment code op 4 (ext+166) w =
    runSegment code op 2 (ext+168) (put (put w 10 (op.plus (w 18) 0)) 12 (op.plus 0 0))
  span : Replay.callTarget code (ext+168) = some (address take)
  back : ∀ w, runSegment code rv 1 (ext+170) w = .tail (address (ext+502)) w

structure Shared (text : List Nat) (start ext byte take : Nat) : Prop where
  exit_ : ScanExit text start
  byte_ : Link.Leaf text byte rsByteBytes
  take_ : Link.Leaf text take rsTakeBytes
  common : Common (loadLinked text 0) start ext byte take

structure Scan (domain : Nat → Prop) (v u w : Registers) (pc p len start : Nat)
    (a m : RAM) (bs : List UInt8) : Prop extends Live domain v u w pc p len start a m bs where
  reader : w 18 = v 12
  scan : w 19 ≠ 0

theorem Scan.write (h : Scan domain v u w pc p len start a m bs) (i x : Nat)
    (ok : (volatile i || i == 1) = true) : Scan domain v u (put w i x) pc p len start a m bs := by
  have ne : i ≠ 18 ∧ i ≠ 19 := by simp [volatile] at ok; omega
  refine ⟨h.toLive.write i x ?_, ?_, ?_⟩
  · simp [ExtensionOp.slots] at ok ⊢
    grind
  · rw [put, if_neg (Ne.symm ne.1), h.reader]
  rw [put, if_neg (Ne.symm ne.2)]
  exact h.scan

theorem Scan.store (h : Scan domain v u w pc p len start a m bs) (x : Nat) (low : pos < 3800) :
    Scan domain v u w pc p len start (storeLE a 1 (v 2-4000+pos) x) m bs :=
  ⟨h.toLive.store x low, h.reader, h.scan⟩

theorem Shared.reject (r : Shared text start ext byte take)
    (hit : Link.AtPC text domain s fuel (ext+501) w a)
    (h : Live domain v u w pc p len start a m bs) :
    OperandStep text domain s v pc p len m none := by
  have stop := hit.then_tail r.exit_.image (by decide) (r.common.zero rv w)
  exact ⟨a, h.away, (h.write 10 (rv.plus 0 0) (by decide)).finish r.common.layout r.exit_ stop⟩

theorem Shared.skip (r : Shared text start ext byte take)
    (hit : Link.AtPC text domain s fuel (ext+166) w a)
    (h : Scan domain v u w pc p len start a m bs) (width : w 11 = k) :
    OperandStep text domain s v pc p len m (Wire.fixed k bs) := by
  have step := r.common.skip rv w
  rw [Replay.direct_call r.common.span, h.reader,
    show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (h.caller.fits 12)] at step
  have call := hit.then_tail r.exit_.image (by decide) step
  have args := ((h.write 10 (v 12) rfl).write 12 (rv.plus 0 0) rfl).write 1 (address (ext+170)) rfl
  obtain ⟨t, abi, out⟩ := operand_skip r.take_ call (pc := ext+170) rfl rfl width rfl
    h.caller.header h.input
  rw [fixed_span]
  by_cases ok : k ≤ bs.length
  · rw [if_pos ok] at out ⊢
    obtain ⟨one, back, input⟩ := out
    have live := args.toLive.keep abi input
      (fun _ _ cursor => store_outside _ _ _ _ _ cursor)
    have done := live.finish r.common.layout r.exit_
      (back.then_tail r.exit_.image (by decide) (r.common.back t))
    rw [one] at done
    exact ⟨_, live.away, done, input⟩
  rw [if_neg ok] at out ⊢
  obtain ⟨zero, back⟩ := out
  have live := args.toLive.keep abi h.input (fun _ _ _ => rfl)
  have done := live.finish r.common.layout r.exit_
    (back.then_tail r.exit_.image (by decide) (r.common.back t))
  rw [zero] at done
  exact ⟨_, live.away, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
