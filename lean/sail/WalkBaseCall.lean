import WalkByte
import BaseScan

/-! The ordinary and packed paths call scan_base at different PCs.
  They pass the same reader pointer and high nibble. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def baseArgs (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 12) 0)) 11 (op.plus (w 14) 0)

def baseEntry (site : Nat) (w : Registers) :=
  put (baseArgs rv w) 1 (address (site+4))

structure BaseCall (code : List Insn) (site : Nat) (l : Base.Site) : Prop where
  args : ∀ op w, runSegment code op 4 site w =
    runSegment code op 2 (site+2) (baseArgs op w)
  call : Replay.callTarget code (site+2) = some (address l.start)

def ScanResult (v : Registers) (p len : Nat) (a : RAM) (status : Nat) :
    Option Wire.Frame → Prop
  | none => status = 0
  | some (.op _ rest) => status = 1 ∧ OperandReader (v 12) p len a rest
  | _ => False

variable {domain : Nat → Prop} {v w u : Registers} {pc p len site fuel addr : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {l : Base.Site} {bs : List UInt8} {b : UInt8}

theorem baseEntry.kept (site : Nat) (w : Registers) : Restores w (baseEntry site w) := by
  intro i link quiet
  have ne : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
  simp only [baseEntry, baseArgs, put, link, ne, ↓reduceIte]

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

theorem BaseCall.run (code : BaseCall (loadLinked text 0) site l)
    (scanner : Base.Scanner text bytes addr l)
    (hit : Link.AtPC text domain s fuel site w m) (frame : Frame domain v pc w m)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m bs)
    (rom : Link.Rodata domain addr bytes m) (safe : 0x1b29c ≤ v 2-256 ∨ v 2 ≤ 0x1b28c)
    (rd : w 12 = v 12) (upper : w 14 = b.toNat / 16) (atom : Wire.CScanBase.Atom)
    (family : b.toNat / 16 = atom.family) (ordinary : b ≠ 0xcf) :
    ∃ cost t a, Frame domain v pc t a ∧ Outside v a m ∧
      ScanResult v p len a (t 10) (Wire.frame b bs) ∧
      Link.AtPC text domain s cost (site+4) t a := by
  have setup := code.args rv w
  rw [Replay.direct_call code.call] at setup
  have first := hit.then_tail scanner.byte.toImage (by decide) setup
  have entered := first
  obtain ⟨_, _, ready, _⟩ := entered
  let u := baseEntry site w
  have regs : Restores w u := baseEntry.kept site w
  have sp : u 2 = base v := (regs 2 (by decide) rfl).trans frame.sp
  have arg : u 10 = v 12 := by
    change rv.plus (w 12) 0 = v 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have op : u 11 = b.toNat / 16 := by
    change rv.plus (w 14) 0 = b.toNat / 16
    rw [upper]; exact Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)
  have r := h.baseResources (site := site) sp arg rfl (frame.nested_fits h.fits regs ready)
  have top := h.top
  have room := h.room
  have stack := r.top
  obtain ⟨cost, t, a, abi, kept, path, result⟩ :=
    scanner.frame (v := u) first r (arg.symm ▸ input) rom (by omega) atom b op family ordinary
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
