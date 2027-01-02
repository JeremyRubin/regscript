import WalkAluFields
import VerifierAluTable

/-! Read the group selected by the two packed fields from the linked image. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

private theorem address_eq {k : Nat} (index : w 13 = k) (bound : k < 996) :
    rv.plus (addressRegs rv w 10) 0 = 0x1c138 + 2 * k := by
  change rv.plus (rv.plus 0x1c138 (rv.left (w 13) 1)) 0 = _
  rw [index, show rv.left k 1 = 2 * k by
    change (k <<< 1) % 2^64 = _
    rw [Nat.shiftLeft_eq]; omega]
  change ((0x1c138 + 2 * k) % 2^64 + 0) % 2^64 = _
  omega

private theorem registers (w : Registers) (x y e : Nat) :
    Preserved w (unpack rv (addressRegs rv (classified rv w x y)) e) := by
  unfold unpack addressRegs classified
  iterate 24 refine Preserved.trans ?_ (Preserved.put_reg _ _ _ (by decide))
  exact Preserved.refl _

theorem ExecCode.fetch (code : ExecCode (loadLinked text 0) site) (image : Link.Image text)
    (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+20) w a)
    (frame : Nested layout domain v pc u m w a) (rom : Link.Rodata domain dataAddress rodata a)
    (mode : w 18 = 0) (bound : Extensions.Alu.slot x y < 996)
    (left : readLE a 1 (w 2+39) = x.toNat) (right : readLE a 1 (w 2+38) = y.toNat) :
    ∃ n t e, Preserved w t ∧ aluTable[Extensions.Alu.slot x y]? = some e ∧
      e < 2560 ∧ Fields t e x y ∧ Link.AtPC text domain s n (site+46) t a := by
  let c := classified rv w x.toNat y.toNat
  have := frame.sp
  have := h.top
  have := h.fits 2
  have := layout.below h
  have := layout.top h
  have : layout.size = 80 := rfl
  have start : Link.AtPC text domain s (fuel+10) (site+30) c a := by
    apply hit.then_segment image (by decide)
    rw [code.classify, show rv.plus (w 2) 39 = w 2+39 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (w 2) 38 = w 2+38 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) left ?_
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) right ?_
    rw [if_neg (fun ne => ne mode)]
    exact .tail _ _ _ _
  have index : c 13 = Extensions.Alu.slot x y := slot_eq x y
  have test := code.test c
  rw [if_neg (by omega)] at test
  have run := (start.then_tail image (by decide) test).then_tail image (by decide)
    (code.addressOf rv c)
  obtain ⟨mapped, e, read, entry, small⟩ := lookup rom bound
  refine ⟨_, unpack rv (addressRegs rv c) e, e, registers w _ _ e, entry,
    small, unpack_fields small rfl rfl, run.then_segment image (show 0 < 10 by decide) ?_⟩
  rw [code.entry, address_eq index bound]
  exact Link.Reaches.load mapped read (.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
