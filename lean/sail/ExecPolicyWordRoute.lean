import ExecPolicyRun

/-! The ARG arm shares the constant reader. The five word operations
  share a second dispatch that distinguishes the two witness loads
  from conversions with a source operand. -/
namespace RegScript.RV64.SailProof.PolicyOp.Words

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text bytes : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers}
  {pc policy fuel addr : Nat} {m : RAM}

def start (kind : Nat) :=
  if kind = 1 then 170 else if kind = 43 then 205 else if kind = 42 then 42 else 237

structure Route (text bytes : List Nat) (addr policy : Nat) : Prop where
  table : ∀ {domain m}, Link.Rodata domain addr bytes m → ∀ i : Fin 47,
    i.val = 1 ∨ 42 ≤ i.val → Target domain m policy i (if i.val = 1 then 170 else 38)
  compact : ∀ w, runSegment (loadLinked text 0) rv 2 (policy+38) w =
    .tail (address (if w 18 = 43 then policy+205 else policy+40)) (put w 10 43)
  narrow : ∀ w, runSegment (loadLinked text 0) rv 2 (policy+40) w =
    .tail (address (if w 18 ≠ 42 then policy+237 else policy+42)) (put w 10 42)

private theorem Active.temp (active : Active domain v w pc m) (n : Nat) :
    Active domain v (put w 10 n) pc m :=
  ⟨active.put _ _ (by decide), active.machine, active.dest, active.kind, active.reader⟩

theorem Route.enter (code : Route text bytes addr policy)
    (entry : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m) (stack : Stack domain v pc)
    (kind : v 12 = 1 ∨ 42 ≤ v 12) (bound : v 12 < 47)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr) :
    ∃ f t, Active domain v t pc (saved v m) ∧
      Link.AtPC text domain s f (policy+start (v 12)) t (saved v m) := by
  have table := code.table (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun i hi => (saved.keep stack.room (by omega)).trans (rom.bytes i hi)⟩
    ⟨v 12, bound⟩ kind
  obtain ⟨u, active, first⟩ := entry.run image hit stack rfl table
  dsimp only at first
  unfold start
  by_cases arg : v 12 = 1
  · rw [if_pos arg] at first ⊢
    exact ⟨_, _, active, first⟩
  rw [if_neg arg] at first ⊢
  have test := first.then_tail image (by decide) (code.compact _)
  rw [active.kind] at test
  have held := Active.temp active 43
  by_cases compact : v 12 = 43
  · rw [if_pos compact] at test ⊢
    exact ⟨_, _, held, test⟩
  rw [if_neg compact] at test ⊢
  have next := test.then_tail image (by decide) (code.narrow _)
  rw [held.kind] at next
  refine ⟨fuel+20+2+2, _, Active.temp held 42, ?_⟩
  by_cases narrow : v 12 = 42
  · rw [if_pos narrow]
    rwa [if_neg (show ¬v 12 ≠ 42 from fun ne => ne narrow)] at next
  rw [if_neg narrow]
  rwa [if_pos narrow] at next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Words
