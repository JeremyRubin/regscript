import WalkByte
import BaseScan

/-! Pass the reader and high nibble to scan_base from the operand switch. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def baseArgs (chain : Bool) (op : Alu) (w : Registers) :=
  if chain then put (put w 11 (op.plus 0 14)) 10 (op.plus (w 12) 0) else
  put (put w 10 (op.plus (w 12) 0)) 11 (op.plus (w 16) 0)

def baseEntry (chain : Bool) (site : Nat) (w : Registers) :=
  put (baseArgs chain rv w) 1 (address (site+4))

structure BaseCall (code : List Insn) (site : Nat) (l : Base.Site)
    (chain : Bool := false) : Prop where
  args : ∀ op w, runSegment code op 4 site w =
    runSegment code op 2 (site+2) (baseArgs chain op w)
  call : Replay.callTarget code (site+2) = some (address l.start)

def ScanResult (v : Registers) (p len : Nat) (a : RAM) (status : Nat) :
    Option Wire.Frame → Prop
  | none => status = 0
  | some (.op _ rest) => status = 1 ∧ OperandReader (v 12) p len a rest
  | _ => False

variable {domain : Nat → Prop} {v w u : Registers} {pc p len site fuel addr : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {l : Base.Site} {bs : List UInt8} {b : UInt8}

theorem baseEntry.kept (chain : Bool) (site : Nat) (w : Registers) : Restores w (baseEntry chain site w) := by
  intro i link quiet
  have ne : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
  cases chain <;> simp only [baseEntry, baseArgs, put, link, ne, ↓reduceIte, Bool.false_eq_true]

theorem Caller.baseResources (h : Caller domain v pc p len)
    (sp : u 2 = base v) (rd : u 10 = v 12) (link : u 1 = address (site+4))
    (fits : ∀ i, u i < 2^64) : Base.Resources domain u p len (site+4) := by
  have := h.top
  have := h.room
  have := h.reader
  have := h.bytes
  refine ⟨by omega, fits, link, ?_, rd.symm ▸ h.header, h.program, ?_, ?_⟩
  all_goals unfold Base.base
  · exact fun i lo hi => h.stack i (by omega) (by omega)
  all_goals omega

theorem BaseCall.run {chain : Bool} (code : BaseCall (loadLinked text 0) site l chain)
    (scanner : Base.Scanner text bytes addr l)
    (hit : Link.AtPC text domain s fuel site w m) (frame : Frame domain v pc w m)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m bs)
    (rom : Link.Rodata domain addr bytes m) (safe : 0x1bed7 ≤ v 2-4016 ∨ v 2 ≤ 0x1bec7)
    (rd : w 12 = v 12) (upper : (if chain then 14 else w 16) = b.toNat / 16)
    (family : b.toNat / 16 ∈ [0,4,6,7,13,14]) :
    ∃ cost t a, Frame domain v pc t a ∧ Outside v a m ∧
      ScanResult v p len a (t 10) (Wire.frame b bs) ∧
      Link.AtPC text domain s cost (site+4) t a := by
  have setup := code.args rv w
  rw [Replay.direct_call code.call] at setup
  have first := hit.then_tail scanner.byte.toImage (by decide) setup
  have entered := first
  obtain ⟨_, _, ready, _⟩ := entered
  let u := baseEntry chain site w
  have regs : Restores w u := baseEntry.kept chain site w
  have sp : u 2 = base v := (regs 2 (by decide) rfl).trans frame.sp
  have arg : u 10 = v 12 := by
    have eq : rv.plus (w 12) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
    cases chain <;> exact eq
  have op : u 11 = b.toNat / 16 := by
    rw [← upper]
    cases chain
    · exact Nat.mod_eq_of_lt (by change w 16 = _ at upper; have := b.toNat_lt; omega)
    rfl
  have r := h.baseResources (site := site) sp arg rfl (frame.nested_fits h.fits regs ready)
  have top := h.top
  have room := h.room
  have stack := r.top
  obtain ⟨cost, t, a, abi, kept, path, result⟩ :=
    scanner.frame (v := u) first r (arg.symm ▸ input) rom (by omega) b op family
  refine ⟨cost, t, a, frame.keep (fun i ne q => (abi i q).trans (regs i ne q)) ?_,
    ?_, ?_, path⟩
  · intro i lo hi
    have := frame.sp
    have := h.reader
    exact kept i (by omega) (by rw [arg]; omega)
  · intro i away cursor
    exact kept i (by omega) (by rw [arg]; exact cursor)
  rw [arg] at result
  cases eq : Wire.frame b bs with
  | none => rw [eq] at result; exact result
  | some f => rw [eq] at result; cases f <;> exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
