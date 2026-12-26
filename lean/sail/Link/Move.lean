import Link.Image
import RegScript.RVSpills

/-! The linked memmove boundary is 0x40008. Read every source byte
  from the incoming RAM so overlapping copies have the C semantics. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

def moveBytes (m : RAM) (dst src n : Nat) : RAM :=
  fun k => if dst ≤ k ∧ k < dst+n then m (src+(k-dst)) else m k

structure MoveCall (domain : Nat → Prop) (w : Registers) (pc : Nat) : Prop where
  link : w 1 = address pc
  room : w 10+w 12 ≤ 2^64
  target : Mapped domain (w 12) (w 10)
  bound : w 11+w 12 ≤ 2^64
  source : Mapped domain (w 12) (w 11)

inductive ThroughMoves (text : List Nat) (domain : Nat → Prop) (post : Cpu → Prop) : Cpu → Prop where
  | done {s} : post s → ThroughMoves text domain post s
  | call {s fuel pc w m} : AtPC text domain s fuel 49154 w m → MoveCall domain w pc →
      (∀ back t, Ready back t (ptr pc) → Covers back (moveBytes m (w 10) (w 11) (w 12)) domain →
        Restores w t → ThroughMoves text domain post back) → ThroughMoves text domain post s

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {post other : Cpu → Prop}
  {m : RAM} {dst src n : Nat}

theorem moveBytes.read (i : Nat) (inside : i < n) : moveBytes m dst src n (dst + i) = m (src + i) := by
  rw [moveBytes, if_pos (by omega), Nat.add_sub_cancel_left]

theorem ThroughMoves.bind (run : ThroughMoves text domain post s)
    (step : ∀ t, post t → ThroughMoves text domain other t) : ThroughMoves text domain other s := by
  induction run with
  | done h => exact step _ h
  | call hit valid _ ih => exact .call hit valid ih

theorem ThroughMoves.map (run : ThroughMoves text domain post s)
    (step : ∀ t, post t → other t) : ThroughMoves text domain other s :=
  run.bind (fun t h => .done (step t h))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
