import Link.Spills
import Link.Epilogue

/-! The rs_write_value frame is below the visitor. Its six saved
  words occupy bytes 0 through 47. Both successful writes and failed
  external stores use the same epilogue. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}

def slots : List (Nat × Nat) := [(1,40), (8,32), (9,24), (18,16), (19,8), (20,0)]

def base (v : Registers) := v 2 - 48
def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (base v) slots) m

structure Layout (code : List Insn) (cell : Nat) : Prop where
  push : ∀ op v, runSegment code op 7 cell v =
    let f := op.plus (v 2) (2^64-48)
    Spill.save op v f (.tail (address (cell+7)) (put v 2 f)) slots
  success : ∀ op v, runSegment code op 1 (cell+72) v =
    .tail (address (cell+73)) (put v 14 (op.plus 0 1))
  pop : ∀ op w, runSegment code op 9 (cell+73) w =
    Spill.restore op (w 2) (fun t =>
      dispatch code.length (jalrTarget (t 1) 0)
        (put (put t 2 (op.plus (t 2) 48)) 10 (op.plus (t 14) 0))
        (runSegment code op 0)) slots w

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 48 ≤ v 2
  mapped : Mapped domain 48 (base v)

theorem slots.inside : ∀ x ∈ slots, x.2+8 ≤ 48 := by decide

theorem saved.keep {k : Nat} (room : 48 ≤ v 2) (away : k < base v ∨ v 2 ≤ k) :
    saved v m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  unfold base at *
  omega

theorem Stack.top (stack : Stack domain v pc) : base v+48 = v 2 :=
  Nat.sub_add_cancel stack.room

theorem Layout.enter (code : Layout (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel cell v m) (stack : Stack domain v pc) :
    Link.AtPC text domain s (fuel+7) (cell+7) (put v 2 (base v)) (saved v m) := by
  have := stack.fits 2
  have := stack.room
  have top := stack.top
  have sp : rv.plus (v 2) (2^64-48) = base v := by
    simp only [rv, add, base]; omega
  apply hit.then_segment image (by decide)
  rw [code.push]
  dsimp only
  rw [sp]
  exact Link.Reaches.save (size := 48) (by omega) (fun x h => (slots.inside x h))
    (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
