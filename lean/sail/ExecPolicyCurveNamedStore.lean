import ExecPolicyCurveNamedCode

/-! A named domain carries no descriptor. Both the pointer and length
  are overwritten even if the previous domain had an explicit descriptor. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve.Named

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy compact fuel p len : Nat} {work : Work}
  {id : UInt8} {rest : List UInt8}

def installed (v : Registers) (m : RAM) (id : UInt8) : RAM :=
  let z := storeLE m 4 (v 10+328) id.toNat
  let z := storeLE z 4 (v 10+332) (if id = 0 then 32 else 66)
  storeLE (storeLE z 8 (v 10+336) 0) 8 (v 10+344) 0

theorem installed.keep (i : Nat) (gap : i < v 10+328 ∨ v 10+352 ≤ i) :
    installed v m id i = m i := by
  unfold installed
  iterate 4 rw [store_outside _ _ _ _ _ (by omega)]

theorem installed.fields (v : Registers) (m : RAM) (id : UInt8) :
    let z := installed v m id
    readLE z 4 (v 10+328) = id.toNat ∧
    readLE z 4 (v 10+332) = (if id = 0 then 32 else 66) ∧
    readLE z 8 (v 10+336) = 0 ∧ readLE z 8 (v 10+344) = 0 := by
  have := id.toNat_lt
  dsimp only [installed]
  refine ⟨?_,?_,?_,?_⟩
  · iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by split <;> decide)
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  exact read_store _ _ _ _ (by decide)

theorem Code.install (code : Code text policy compact) (layout : Layout (loadLinked text 0) policy)
    (hit : Link.AtPC text domain s fuel (policy+1071) w m) (live : Live domain v w pc m)
    (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 10)
    (ok : w 10 = 1) (value : w 11 = id.toNat) (width : w 12 = if id = 0 then 32 else 66) :
    Answer text domain s v pc (installed v m id) true := by
  have held : Frame domain v w pc (installed v m id) :=
    live.toFrame.keep (.refl _) (fun i lo hi => installed.keep i (by omega))
  refine held.answer (fuel := fuel+5) (ok := true) layout code.leaf.toImage ?_ ok
  apply hit.then_segment code.leaf.toImage (by decide)
  rw [code.store, live.machine, value, width,
    show rv.plus (v 10) 328 = v 10+328 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 332 = v 10+332 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 336 = v 10+336 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega)]
  have := id.toNat_lt
  have small : (if id = 0 then 32 else 66) < 2^32 := by split <;> decide
  exact Link.Reaches.store (Nat.mod_eq_of_lt (show id.toNat < 2^32 by omega))
    (.store (Nat.mod_eq_of_lt small) (.store rfl (.store rfl (.tail _ _ _ _))))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve.Named
