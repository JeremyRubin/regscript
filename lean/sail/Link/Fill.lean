import Link.Image
import RegScript.RVSpills

/-! Each call must reach the linked memset entry at 0x40004 by Sail
  execution. Resume at its link for every return preserving the ABI
  and filling the specified byte range. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

def fillBytes (m : RAM) (dst byte n : Nat) : RAM :=
  fun p => if dst ≤ p ∧ p < dst+n then byte.toUInt8 else m p

structure FillCall (domain : Nat → Prop) (w : Registers) (pc : Nat) : Prop where
  link : w 1 = address pc
  fits : w 10+w 12 ≤ 2^64
  mapped : Mapped domain (w 12) (w 10)

inductive ThroughFills (text : List Nat) (domain : Nat → Prop) (post : Cpu → Prop) : Cpu → Prop where
  | done {s} : post s → ThroughFills text domain post s
  | call {s fuel pc w m} : AtPC text domain s fuel 49153 w m → FillCall domain w pc →
      (∀ back t, Ready back t (ptr pc) → Covers back (fillBytes m (w 10) (w 11) (w 12)) domain →
        Restores w t → ThroughFills text domain post back) → ThroughFills text domain post s

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {post other : Cpu → Prop}

theorem ThroughFills.bind (run : ThroughFills text domain post s)
    (step : ∀ t, post t → ThroughFills text domain other t) : ThroughFills text domain other s := by
  induction run with
  | done h => exact step _ h
  | call hit valid _ ih => exact .call hit valid ih

theorem ThroughFills.map (run : ThroughFills text domain post s)
    (f : ∀ t, post t → other t) : ThroughFills text domain other s :=
  run.bind fun t h => .done (f t h)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
