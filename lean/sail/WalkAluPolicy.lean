import WalkAluDescriptor
import ExecPolicySizeTail

/-! Enter the policy kernel with the ALU's local reader. The 640-byte
policy frame lies below both the selector pair and the ALU spills. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len site policy fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {x y kind : UInt8}

structure PolicyInput (domain : Nat → Prop) (w t : Registers) (site : Nat) (a : RAM)
    (x y kind : UInt8) : Prop where
  stack : PolicyOp.Stack domain t (site+78)
  sp : t 2 = w 2
  machine : t 10 = w 9
  reader : t 11 = w 2+8
  kindEq : t 12 = kind.toNat
  dest : t 13 = w 8
  header : Mapped domain 24 (t 11)
  wire : Mapped domain 2 (t 2+36)
  input : OperandReader (t 11) (t 2+36) 2 a [x,y]

private theorem fits (h : Caller domain v pc p len)
    (n : Nested layout domain v pc u m t a)
    (hit : Link.AtPC text domain s fuel policy t a) : ∀ i, t i < 2^64 := by
  apply PolicyOp.Size.AtWord.fits hit h.fits
  intro i outside
  have quiet : volatile i = false := by simp [volatile]; omega
  rw [n.fixed i quiet (by omega) (by simp [layout]; omega)]
  exact n.outer.fixed i quiet (by omega) (by simp [slots]; omega)

theorem PolicyCode.enter (code : PolicyCode (loadLinked text 0) site policy)
    (image : Link.Image text) (h : Caller domain v pc p len)
    (n : Nested layout domain v pc u m w a)
    (hit : Link.AtPC text domain s fuel (site+63) w a)
    (rom : KindTable domain a) (safe : 0x1c938+10 ≤ w 2 ∨ w 2+80 ≤ 0x1c938)
    (op : Extensions.Alu.kinds[w 10]? = some kind)
    (first : readLE a 1 (w 2+36) = x.toNat) (second : w 11 = y.toNat) :
    let z := readerRAM a (w 2) y
    ∃ t, PolicyInput domain w t site z x y kind ∧ Nested layout domain v pc u m t z ∧
      Link.AtPC text domain s (fuel+10+5) policy t z := by
  intro z
  have := h.room
  have := h.fits 2
  have := h.top
  have := layout.top h
  have : layout.size = 80 := rfl
  have := n.sp
  have room : w 2+80 < 2^64 := by omega
  have setup := code.install image hit room rom safe op second
  have entry := setup.then_tail image (by decide) (code.call _)
  let t := policyArgs (descriptorRegs rv w kind.toNat) site
  have live : Nested layout domain v pc u m t z := by
    unfold t policyArgs descriptorRegs
    iterate 10 refine Nested.write ?_ _ _ (by decide)
    exact readerRAM.nested h n
  have size := fits h n hit
  have rd : t 11 = w 2+8 := by
    change rv.plus (w 2) 8 = _
    exact Nat.mod_eq_of_lt (by omega)
  have sp : t 2 = w 2 := rfl
  have stack : PolicyOp.Stack domain t (site+78) := by
    refine ⟨fits h live entry, rfl, by omega, ?_⟩
    unfold PolicyOp.base
    exact fun i lo hi => h.stack i (by omega) (by omega)
  refine ⟨t, ⟨stack, sp, ?_, rd, rfl, ?_, ?_, ?_, ?_⟩, live, entry⟩
  · exact Nat.mod_eq_of_lt (size 9)
  · exact Nat.mod_eq_of_lt (size 8)
  · exact fun i lo hi => h.stack i (by omega) (by omega)
  · exact fun i lo hi => h.stack i (by omega) (by omega)
  rw [rd, sp]
  exact readerRAM.input room first

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
