import ExecProductCompute
import ExecProductNumber

/-! The product loop reads a selector and converts its source
  before advancing to the next operand. Registers carrying earlier
  inputs or product limbs survive both operations. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM} {text : List Nat}
  {pc product byte source p len : Nat} {lookup : UInt8 → Option Bytes}

theorem readNumber (layout : Layout (loadLinked text 0) product)
    (leaf : Link.Leaf text byte rsByteBytes)
    (sites : ∀ arg : Operand, ReadCode (loadLinked text 0) product (product+arg.start) byte source)
    (numbers : ∀ arg, NumberCode (loadLinked text 0) product arg)
    (room : v 10+352 ≤ 2^64) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (resolve : ∀ start sel, Resolve text domain s v pc start source m sel (lookup sel)) :
    ReadNumber text domain s v pc product p len m
      (fun sel => (lookup sel).bind (ReleaseWords.numeric sel)) := by
  intro arg sel bs a w n writes live input hit
  obtain ⟨z, updated, fetched⟩ := (sites arg).fetch layout leaf hit live room above header wire
    apart input writes (resolve _ sel)
  refine ⟨z, updated, ?_⟩
  dsimp only
  cases found : lookup sel <;> rw [found] at fetched
  · exact fetched
  rename_i xs
  obtain ⟨_, _, _, active, saved, low, high, cursor, tag, span, next⟩ := fetched
  have converted := (numbers arg).run layout leaf.toImage next active tag span
  rw [Option.bind_some]
  cases result : ReleaseWords.numeric sel xs <;> rw [result] at converted
  · exact converted
  obtain ⟨k, t, ctx, keep, left, right, value, done⟩ := converted
  exact ⟨k, t, ctx, fun ne => (keep ne).trans saved, left.trans low,
    fun ne => (right ne).trans high, value, cursor, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
