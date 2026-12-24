import SourceRoute
import SourceTables

/-! In deque mode a zero selector indexes a table of 16 lengths.
  The ordinal selector returns a one-byte span into the machine
  only when a loop is active. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {flag : Nat}

private theorem index (selector : w 11 = sel.toNat) :
    rv.plus (tableRegs rv w 10) 0 = 0x1b3cc+2*(sel.toNat%16) := by
  have formula (op : Alu) : tableRegs op w 10 =
      op.plus (op.plus 0x1b000 0x3cc) (op.left (op.mask (w 11) 15) 1) := rfl
  rw [formula, selector]
  exact (show ∀ i : Fin 256,
    rv.plus (rv.plus 0x1b3cc (rv.left (rv.mask i.val 15) 1)) 0 =
      0x1b3cc+2*(i.val%16) by decide +kernel) sel.toFin

theorem Code.zeroSpan (code : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Selected text domain s v m sel (source+50)) (abi : Args v pc sel)
    (mapped : Mapped domain 8 (v 10+352)) (value : readLE m 8 (v 10+352) = pool)
    (live : pool ≠ 0) (data : Tables domain m) :
    Back text domain s v pc 1 (output v 0x1b2cc (RestrictedC.zeroLength sel.toNat) m) := by
  obtain ⟨fuel, w, f, entry⟩ := hit
  have := abi.machine
  let t := put w 10 pool
  have next : Link.AtPC text domain s (fuel+2) (source+52) t m := by
    apply entry.then_segment image (by decide)
    rw [code.pool, f.machine,
      show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load mapped value ?_
    rw [if_neg live]
    exact Link.Reaches.tail _ _ _ _
  let u := put (tableRegs rv t) 11 (RestrictedC.zeroLength sel.toNat)
  have result : Link.AtPC text domain s (fuel+2+7) (source+114) u m := by
    apply next.then_segment image (by decide)
    rw [code.table]
    dsimp only
    rw [index (w := t) f.selector]
    obtain ⟨ok, len⟩ := data.length sel
    exact Link.Reaches.load ok len (Link.Reaches.tail _ _ _ _)
  have saved : Preserved v u := by
    unfold u tableRegs t
    iterate 7 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact f.saved
  exact code.writeSpan image (result.then_tail image (by decide) (code.zeroPtr u))
    abi ((saved.trans (.put_reg _ _ _ rfl)).trans (.put_reg _ _ _ rfl)) f.dest rfl rfl

theorem Code.loopIndex (code : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Selected text domain s v m sel (source+65)) (abi : Args v pc sel)
    (mapped : Mapped domain 1 (v 10+73)) (value : readLE m 1 (v 10+73) = flag) :
    if flag = 0 then Back text domain s v pc 0 m
    else Back text domain s v pc 1 (output v (v 10+72) 1 m) := by
  obtain ⟨fuel, w, f, entry⟩ := hit
  have := abi.machine
  let t := put w 11 flag
  have next : Link.AtPC text domain s (fuel+2)
      (if flag = 0 then source+141 else source+67) t m := by
    apply entry.then_segment image (by decide)
    rw [code.active, f.machine,
      show rv.plus (v 10) 73 = v 10+73 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load mapped value ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have saved : Preserved v t := f.saved.trans (.put_reg _ _ _ rfl)
  split
  · rename_i absent
    rw [if_pos absent] at next
    exact code.missing image next abi saved
  rename_i live
  rw [if_neg live] at next
  refine code.oneByte image (next.then_tail image (by decide) (code.current rv t)) abi
    ((saved.trans (.put_reg _ _ _ rfl)).trans (.put_reg _ _ _ rfl)) f.dest ?_ rfl
  change rv.plus (t 10) 72 = _
  rw [show t 10 = v 10 from f.machine]
  exact Nat.mod_eq_of_lt (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
