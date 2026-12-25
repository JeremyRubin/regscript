import ExecPolicyArithResultCode

/-! Use the unsigned guard and the loaded table word to enter
  the selected block with both numeric inputs still live. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 125000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel addr : Nat} {kind : UInt8} {x y : UInt64}

theorem Target.ofData (rom : Link.Rodata domain 0x1b078 bytes m)
    (within : 1156 + 4*(kind.toNat-4) + 4 ≤ bytes.length)
    (word : readLE (Link.dataBytes bytes) 4 (1156 + 4*(kind.toNat-4)) = address (policy+arm kind))
    (small : address (policy+arm kind) < 2^31) : Target domain m policy kind := by
  have load := rom.load (offset := 1156 + 4*(kind.toNat-4)) (n := 4) within
  rw [← Nat.add_assoc] at load
  exact ⟨load.1, load.2.trans word, small⟩

private theorem Dispatch.enter (code : Dispatch (loadLinked text 0) bytes addr policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1027) w m)
    (simple : Simple kind) (index : w 18 = kind.toNat-4) (target : Target domain m policy kind) :
    Link.AtPC text domain s (fuel+6) (policy+arm kind) (jump rv w (address (policy+arm kind))) m := by
  have place : rv.plus (rv.plus (rv.plus 0x1b000 0x4fc) (rv.left (kind.toNat-4) 2)) 0 = slot kind := by
    rcases simple with rfl | rfl | rfl | rfl <;> decide +kernel
  apply hit.then_segment image (by decide)
  rw [code.select, index, place]
  refine Link.Reaches.load target.mapped target.word ?_
  have go : jump rv w (address (policy+arm kind)) 11 = address (policy+arm kind) :=
    if_pos target.small
  dsimp only
  rw [go, target_aligned (by have := target.small; omega) (by unfold address origin; omega),
    dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

theorem Dispatch.run (code : Dispatch (loadLinked text 0) bytes addr policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1023) w m)
    (frame : Frame domain v w pc m) (op : w 18 = kind.toNat) (simple : Simple kind)
    (rom : Link.Rodata domain addr bytes m) :
    ∃ t, Frame domain v t pc m ∧ t 8 = w 8 ∧ t 9 = w 9 ∧ t 20 = w 20 ∧ t 19 = w 19 ∧
      Link.AtPC text domain s (fuel+10) (policy+arm kind) t m := by
  have regs (op : Alu) : adjust op w 18 = op.plus (w 18) (2^64-4) ∧
      adjust op w 11 = op.plus 0 28 := ⟨rfl, rfl⟩
  have index : adjust rv w 18 = kind.toNat-4 := by
    rw [(regs rv).1, op]
    rcases simple with rfl | rfl | rfl | rfl <;> decide +kernel
  have pass : ¬ adjust rv w 11 < adjust rv w 18 := by
    rw [index, (regs rv).2, show rv.plus 0 28 = 28 from rfl]
    rcases simple with rfl | rfl | rfl | rfl <;> decide
  have check := code.guard rv w
  dsimp only at check
  rw [if_neg pass] at check
  have next := code.enter (kind := kind) image (hit.then_tail image (by decide) check)
    simple index (code.target rom kind simple)
  have kept (op : Alu) (dest : Nat) : Frame domain v (jump op (adjust op w) dest) pc m := by
    unfold jump adjust
    iterate 8 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have fields (op : Alu) (dest : Nat) :
      let t := jump op (adjust op w) dest
      t 8 = w 8 ∧ t 9 = w 9 ∧ t 20 = w 20 ∧ t 19 = w 19 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨machine, dst, left, right⟩ := fields rv (address (policy+arm kind))
  exact ⟨_, kept rv (address (policy+arm kind)), machine, dst, left, right, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
