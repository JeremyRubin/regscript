import Execution.Control
import SailDecoder

/-! Check the initial segment of Sail's generated decoder through DIVW.
Specialize two extension queries only after proving the specialization
preserves the actual Sail computation on this profile. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions

noncomputable section

theorem pause : currentlyEnabled .Ext_Zihintpause = pure true := by
  rw [currentlyEnabled, hartSupports]

private def early : extension → SailM Bool
  | .Ext_Zihintpause => pure true
  | .Ext_Zicfilp => pure false
  | e => currentlyEnabled e

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem early_eq (s : Cpu) (p : Profile s) (w : BitVec 32) (rest : SailM instruction)
    (h1 : (Sail.BitVec.extractLsb w 14 0 == 0b110000000010011#15) = false)
    (h2 : (Sail.BitVec.extractLsb w 19 0 == 0x00033#20) = false)
    (h3 : (w == 0x0100000F#32) = false) :
    decode_through_divw currentlyEnabled w rest s = decode_through_divw early w rest s := by
  simp only [decode_through_divw, h1, h2, h3, Bool.and_false, Bool.false_eq_true, if_false,
    early, pause, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, p.cfi]

/-- The decoder receives only the raw word. Its as-yet unexamined suffix
may be any Sail computation, including failure or a state change. -/
def Decodes (w : Nat) (op : instruction) : Prop :=
  ∀ (s : Cpu) (rest : SailM instruction), Profile s →
    decode_through_divw currentlyEnabled (BitVec.ofNat 32 w) rest s = .ok op s

/-- Fast kernel reduction for words that do not reach an M-extension
query. Check the three early masks separately for every word. -/
theorem viaEarly {w : Nat} {op : instruction}
    (h1 : (Sail.BitVec.extractLsb (BitVec.ofNat 32 w) 14 0 == 0b110000000010011#15) = false)
    (h2 : (Sail.BitVec.extractLsb (BitVec.ofNat 32 w) 19 0 == 0x00033#20) = false)
    (h3 : (BitVec.ofNat 32 w == 0x0100000F#32) = false)
    (ok : ∀ rest, decode_through_divw early (BitVec.ofNat 32 w) rest = pure op) :
    Decodes w op := by
  intro s rest p
  rw [early_eq s p _ rest h1 h2 h3, ok]
  rfl

theorem Profile.zmmul {s : Cpu} (h : Profile s) : currentlyEnabled .Ext_Zmmul s = .ok true s := by
  rw [currentlyEnabled]
  simp only [Bind.bind, EStateM.bind, h.enabled, Bool.or_true]
  rfl

theorem low_mul (b : BitVec 3) (zero : b = 0#3) :
    encdec_mul_op_backwards b = pure ⟨.Low, .Signed, .Signed⟩ := by
  subst b
  rfl

theorem high_mul (b : BitVec 3) (high : b = 3#3) :
    encdec_mul_op_backwards b = pure ⟨.High, .Unsigned, .Unsigned⟩ := by
  subst b
  rfl

macro "checkDecode" : tactic => `(tactic|
  first
  | (apply viaEarly <;> first | rfl | (intro rest; rfl))
  | (intro s rest p
     unfold decode_through_divw
     rw [pause]
     simp (config := {decide := true}) only [Bind.bind, EStateM.bind, Pure.pure,
       EStateM.pure, p.cfi, encdec_reg_backwards, low_mul, high_mul, p.enabled, p.zmmul,
       if_true, if_false]
     rfl))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
