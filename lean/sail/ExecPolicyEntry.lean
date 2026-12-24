import ExecPolicyFrame
import Link.Rodata

/-! Follow the policy jump table using its signed 32-bit word.
  Keep the four arguments live in their callee-saved registers. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel : Nat}

variable {i : Fin 47} {offset : Nat}

def slot (i : Fin 47) := 0x1b440 + 4 * i.val

structure Target (domain : Nat → Prop) (m : RAM) (policy : Nat) (i : Fin 47) (offset : Nat) : Prop where
  mapped : Mapped domain 4 (slot i)
  word : readLE m 4 (slot i) = address (policy + offset)
  small : address (policy + offset) < 2^31

def test (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus (w 12) 0)) 8 (op.plus (w 10) 0)
  put (put t 10 (op.plus 0 46)) 12 (op.plus 0 0)

def jump (op : Alu) (w : Registers) (dest : Nat) :=
  let t := put (put w 9 (op.plus (w 13) 0)) 19 (op.plus (w 11) 0)
  let shift := op.left (w 18) 2
  let t := put (put t 10 shift) 11 0x1b000
  let addr := op.plus 0x1b000 0x440
  let t := put (put t 11 addr) 10 (op.plus addr shift)
  put t 10 (op.signed 32 dest)

structure Entry (code : List Insn) (policy : Nat) : Prop extends Layout code policy where
  guard : ∀ op w, runSegment code op 5 (policy+7) w =
    let t := test op w
    if op.plus 0 46 < op.plus (w 12) 0 then .tail (address (policy+988)) t
    else .tail (address (policy+12)) t
  select : ∀ op w, runSegment code op 8 (policy+12) w =
    .read 4 (op.plus (op.plus (op.plus 0x1b000 0x440) (op.left (w 18) 2)) 0) fun dest =>
      let t := jump op w dest
      dispatch code.length (jalrTarget (t 10) 0) t (runSegment code op 0)

private theorem indirect (code : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+12) w m)
    (table : Target domain m policy i offset) (index : w 18 = i.val) :
    Link.AtPC text domain s (fuel+8) (policy+offset)
      (jump rv w (address (policy+offset))) m := by
  have addr : ∀ j : Fin 47,
      rv.plus (rv.plus (rv.plus 0x1b000 0x440) (rv.left j.val 2)) 0 = slot j := by
    decide +kernel
  apply hit.then_segment image (by decide)
  rw [code.select, index, addr]
  refine Link.Reaches.load table.mapped table.word ?_
  have go : jump rv w (address (policy+offset)) 10 = address (policy+offset) :=
    if_pos table.small
  dsimp only
  rw [go, target_aligned (by have := table.small; omega) (by unfold address origin; omega),
    dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

structure Active (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 8 = v 10
  dest : w 9 = v 13
  kind : w 18 = v 12
  reader : w 19 = v 11

theorem Entry.run (code : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m) (stack : Stack domain v pc)
    (index : v 12 = i.val) (table : Target domain (saved v m) policy i offset) :
    ∃ w, Active domain v w pc (saved v m) ∧
      Link.AtPC text domain s (fuel+20) (policy+offset) w (saved v m) := by
  obtain ⟨pushed, frame⟩ := code.enter image hit stack
  let r := put v 2 (base v)
  have eq (k : Nat) : rv.plus (v k) 0 = v k := Nat.mod_eq_of_lt (stack.fits k)
  have small : ¬rv.plus 0 46 < rv.plus (r 12) 0 := by
    change ¬46 < rv.plus (v 12) 0
    rw [eq, index]
    omega
  have testStep := code.guard rv r
  dsimp only at testStep
  rw [if_neg small] at testStep
  have selected := indirect code image (pushed.then_tail image (by decide) testStep) table
    ((eq 12).trans index)
  refine ⟨_, ⟨?_, eq 10, eq 13, eq 12, eq 11⟩, selected⟩
  have kept (op : Alu) (d : Nat) :
      Frame domain v (jump op (test op r) d) pc (saved v m) := by
    unfold jump test
    iterate 11 refine Frame.put ?_ _ _ (by decide)
    exact frame
  exact kept _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
