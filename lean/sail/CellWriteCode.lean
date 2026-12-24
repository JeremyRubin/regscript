import Link.Spills
import Link.Epilogue

/-! The write_cell frame is below the visitor. Its seven saved
  words occupy bytes 8 through 63. Both successful writes and failed
  external stores use the same epilogue. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}

def slots : List (Nat × Nat) := [(1,56), (8,48), (9,40), (18,32), (19,24), (20,16), (21,8)]

def base (v : Registers) := v 2 - 64
def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (base v) slots) m

structure Layout (code : List Insn) (cell : Nat) : Prop where
  push : ∀ op v, runSegment code op 8 cell v =
    let f := op.plus (v 2) (2^64-64)
    Spill.save op v f (.tail (address (cell+8)) (put v 2 f)) slots
  success : ∀ op v, runSegment code op 1 (cell+69) v =
    .tail (address (cell+70)) (put v 10 (op.plus 0 1))
  pop : Link.Epilogue code (cell+70) 64 slots

structure Stack (domain : Nat → Prop) (v : Registers) (pc : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 64 ≤ v 2
  mapped : Mapped domain 64 (base v)

theorem slots.inside : ∀ x ∈ slots, 8 ≤ x.2 ∧ x.2+8 ≤ 64 := by decide

theorem saved.keep {k : Nat} (room : 64 ≤ v 2) (away : k < base v+8 ∨ v 2 ≤ k) :
    saved v m k = m k := by
  apply Spill.untouched_byte
  intro x present
  have := slots.inside x present
  unfold base at *
  omega

theorem Stack.top (stack : Stack domain v pc) : base v+64 = v 2 :=
  Nat.sub_add_cancel stack.room

theorem Layout.enter (code : Layout (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel cell v m) (stack : Stack domain v pc) :
    Link.AtPC text domain s (fuel+8) (cell+8) (put v 2 (base v)) (saved v m) := by
  have := stack.fits 2
  have := stack.room
  have top := stack.top
  have sp : rv.plus (v 2) (2^64-64) = base v := by
    simp only [rv, add, base]; omega
  apply hit.then_segment image (by decide)
  rw [code.push]
  dsimp only
  rw [sp]
  exact Link.Reaches.save (size := 64) (by omega) (fun x h => (slots.inside x h).2)
    (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
