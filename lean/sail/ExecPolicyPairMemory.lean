import ExecPolicyPairFetch

/-! The first operand remains borrowed while the second call writes
  the reader position and a different span descriptor. No separation
  between the two source values themselves is required. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v t : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {p len offset : Nat} {xs bs : Bytes}

def Scratch (v : Registers) (a m : RAM) :=
  ∀ k, (k < base v ∨ v 2 ≤ k) → (k < v 11+16 ∨ v 11+24 ≤ k) → a k = m k

theorem Scratch.next (same : Scratch v a m) :
    Scratch v (OperandReader.advance (v 11) len bs 1 a) m :=
  fun _ area cursor => (store_outside _ _ _ _ _ cursor).trans (same _ area cursor)

theorem Scratch.span {z : RAM} (same : Scratch v a m)
    (top : base v+624 = v 2) (inside : offset+16 ≤ 576)
    (written : ∀ k, k < base v+offset ∨ base v+offset+16 ≤ k → z k = a k) :
    Scratch v z m :=
  fun k area cursor => (written k (by omega)).trans (same _ area cursor)

def Retained (v : Registers) (p : Nat) (xs : Bytes) :=
  xs.length ≠ 0 → (p+xs.length ≤ base v ∨ v 2 ≤ p) ∧
    (p+xs.length ≤ v 11+16 ∨ v 11+24 ≤ p)

def First (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v t : Registers)
    (pc : Nat) (m : RAM) : Option Bytes → Prop
  | none => SourceOp.Reads text domain s t pc m none
  | some value =>
    ∃ p, SourceOp.Back text domain s t pc 1 (SourceOp.output t p value.length m) ∧
      SourceOp.Borrow domain (SourceOp.output t p value.length m) p value ∧
      SourceOp.MeterClear (t 10) p value.length ∧ Retained v p value

theorem Span.second {other : Nat} (span : Span domain v m offset p xs)
    (kept : Retained v p xs) (inside : offset+16 ≤ 576)
    (slot : other+16 ≤ 576) (apart : offset+16 ≤ other ∨ other+16 ≤ offset)
    (top : base v+624 = v 2) (above : v 2 ≤ v 11)
    (same : ∀ k, (k < base v+other ∨ base v+other+16 ≤ k) →
      (k < v 11+16 ∨ v 11+24 ≤ k) → a k = m k) :
    Span domain v a offset p xs := by
  refine ⟨(read_same _ _ ?_).trans span.pointer, (read_same _ _ ?_).trans span.size,
    span.value.keep ?_, span.clear⟩
  · exact fun k lo hi => same k (by omega) (by omega)
  · exact fun k lo hi => same k (by omega) (by omega)
  intro k lo hi
  obtain ⟨slot, cursor⟩ := kept (by omega)
  exact same k (by omega) (by omega)

theorem slotKeepsReader
    (input : OperandReader (v 11) p len m bs)
    (top : base v+624 = v 2) (above : v 2 ≤ v 11)
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (inside : offset+16 ≤ 576)
    (written : ∀ k, k < base v+offset ∨ base v+offset+16 ≤ k → a k = m k) :
    OperandReader (v 11) p len a bs :=
  input.keep (fun i live => written i (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
