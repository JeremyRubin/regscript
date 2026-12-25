import ExecPolicyPackReadFormat

/-! Expose one borrowed input and the conversion entry reached by
  its kind. A missing operand exits before any format read. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Pair CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m a : RAM}
  {text : List Nat} {pc policy fuel operand byte source len p i : Nat}
  {kind sel format : UInt8} {bs xs : Bytes} {work : Work} {x : Option Bytes}

def following (kind format : UInt8) (bs : Bytes) :=
  if kind = 44 then bs else format::bs

theorem ReadCode.run (code : ReadCode (loadLinked text 0) policy operand byte)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (layout : Layout (loadLinked text 0) policy) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (policy+289) w a) (active : Active domain v w pc a)
    (op : v 12 = kind.toNat) (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len a (sel::following kind format bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (writes : Scratch v a m)
    (resolve : ∀ {r t n}, Scratch v r m → Call domain v t pc (policy+289) 16 sel r →
      Link.AtPC text domain s n source t r → First text domain s v t (policy+289+5) r x) :
    ∃ z, Scratch v z m ∧
      match (generalizing := false) x with
      | none => Answer text domain s v pc z false
      | some xs =>
        if kind ≠ 44 ∧ 2 < format.toNat then Answer text domain s v pc z false
        else ∃ n u i, Active domain v u pc z ∧ VerifyMachine domain v z work ∧
          OperandReader (v 11) p len z bs ∧ Span domain v z 16 i xs ∧ Retained v i xs ∧
          (kind ≠ 44 → u 12 = format.toNat ∧ readLE z 1 (base v+543) = format.toNat ∧
            format.toNat ≤ 2) ∧ Link.AtPC text domain s n (policy+offset kind) u z := by
  let z := OperandReader.advance (v 11) len (sel::following kind format bs) 1 a
  have cursor : OperandReader (v 11) p len z (following kind format bs) :=
    input.skip (k := 1) (by simp)
  have read : Scratch v z m := writes.next
  have image := leaf.toImage
  obtain ⟨t, call, next⟩ := code.site.fetch reader image hit active (by decide) data.room
    above header wire input
  have left := resolve read call next
  cases x with
  | none => exact ⟨z, read, code.site.failure layout image call left⟩
  | some xs =>
    obtain ⟨i, back, bytes, clear, kept⟩ := left
    obtain ⟨span, same, n, u, frame, step⟩ := code.site.success image call (by decide)
      back bytes clear
    have top := active.stack.top
    have input' := slotKeepsReader cursor top above apart (by decide : 16+16 ≤ 576) same
    have changed := read.span top (by decide : 16+16 ≤ 576) same
    have route := code.compact u
    rw [frame.kind, op] at route
    have held := frame.keep (.put_reg _ 10 44 rfl) (fun _ _ _ => rfl)
    conv at input' => arg 5; unfold following
    by_cases compact : kind = 44
    · rw [if_neg (show ¬kind.toNat ≠ 44 by subst kind; decide)] at route
      refine ⟨_, changed, ?_⟩
      dsimp only
      rw [if_neg (fun h => h.1 compact), offset, if_pos compact]
      rw [if_pos compact] at input'
      exact ⟨n+2, _, i, held, data.keep (fun k lo hi => changed k (by omega)
        (by omega)), input', span, kept, fun ne => False.elim (ne compact),
        step.then_tail image (by decide) route⟩
    rw [if_pos (show kind.toNat ≠ 44 from fun h => compact (UInt8.toNat_inj.mp h))] at route
    rw [if_neg compact] at input'
    obtain ⟨same', result⟩ := code.withFormat layout leaf
      (step.then_tail image (by decide) route) held op compact header above wire input' apart
      changed span kept
    refine ⟨_, same', ?_⟩
    dsimp only
    by_cases invalid : 2 < format.toNat
    · rw [if_pos invalid] at result
      rwa [if_pos ⟨compact, invalid⟩]
    rw [if_neg invalid] at result
    rw [if_neg (fun h => invalid h.2)]
    obtain ⟨f, r, live, tail, value, reg, stored, endPC⟩ := result
    exact ⟨f, r, i, live, data.keep (fun k lo hi => same' k (by omega) (by omega)),
      tail, value, kept, fun _ => ⟨reg, stored, Nat.le_of_not_lt invalid⟩, endPC⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
