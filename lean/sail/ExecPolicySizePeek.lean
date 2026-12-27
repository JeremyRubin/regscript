import ExecPolicySizeCode

/-! Select the program-length shortcut for selector 15. Peeking preserves the cursor for rs_operand. -/
namespace RegScript.RV64.SailProof.PolicyOp.Size

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel operand word p len : Nat}
  {work : Work} {sel : UInt8} {bs : List UInt8}

theorem Code.read (code : Code (loadLinked text 0) policy operand word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+306) w m)
    (frame : Active domain v w pc m)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (sel::bs)) :
    ∃ t, Active domain v t pc m ∧ t 10 = len-(sel::bs).length ∧
      Link.AtPC text domain s (fuel+3+5)
        (if sel = 15 then policy+314 else policy+489) t m := by
  let pos := len-(sel::bs).length
  let r := put (put w 11 len) 10 pos
  have := input.room
  have := input.range
  have left := input.remaining
  have earlier : pos < len := by unfold pos; rw [List.length_cons] at left ⊢; omega
  have next : Link.AtPC text domain s (fuel+3) (policy+309) r m := by
    apply hit.then_segment image (by decide)
    rw [code.check, frame.reader,
      show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => header i (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun i lo hi => header i (by omega) (by omega)) input.pos ?_
    dsimp only
    rw [if_neg (Nat.not_le_of_lt earlier)]
    exact Link.Reaches.tail _ _ _ _
  let t := peek rv r p sel.toNat
  refine ⟨t, frame.keep ?_ (fun _ _ _ => rfl), rfl, ?_⟩
  · unfold t peek r
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  apply next.then_segment image (by decide)
  rw [code.select, show r 19 = v 11 from frame.reader, show r 10 = pos from rfl,
    show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => header i lo (by omega)) input.data ?_
  rw [show rv.plus p pos = p+pos from Nat.mod_eq_of_lt (by omega),
    show rv.plus (p+pos) 0 = p+pos from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => wire i (by omega) (by omega)) input.head ?_
  dsimp only
  by_cases eq : sel = 15
  · rw [if_neg (show ¬sel.toNat ≠ t 12 from fun ne => ne (congrArg UInt8.toNat eq)), if_pos eq]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (show sel.toNat ≠ t 12 from fun h => eq (UInt8.toNat_inj.mp h)), if_neg eq]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Size
