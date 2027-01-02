import ExecPolicySchnorrClaimCode

/-! The saved callback result is read only for an eight-byte claim.
  The value comparison returns directly through the policy epilogue. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {text : List Nat} {pc policy source fuel p : Nat} {bit : Bool} {xs : Bytes}

private theorem ClaimCode.word (code : ClaimCode (loadLinked text 0) policy source)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1007) w m)
    (live : Active domain v w pc m) (span : Pair.Span domain v m 544 p xs)
    (width : xs.length = 8) (value : readLE m 1 (base v+543) = bit.toNat) :
    Answer text domain s v pc m (xs == ReleaseWords.predicate bit) := by
  obtain ⟨h,g,f,e,d,c,b,a,rfl⟩ := Pack.octets.split width
  let regs (op : Alu) :=
    claimRegs op w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat bit.toNat
  have := live.stack.top
  have := live.stack.fits 2
  have next : Link.AtPC text domain s (fuel+24) (policy+1031) (regs rv) m := by
    apply hit.then_segment image (by decide)
    rw [code.read]
    refine Pack.octets.reaches live.toFrame span (by decide) ?_
    rw [live.sp, show rv.plus (base v) 543 = base v+543 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega))
      value (.tail _ _ _ _)
  have frame (op : Alu) : Frame domain v (regs op) pc m := by
    unfold regs claimRegs
    iterate 24 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  have fields (op : Alu) : regs op 10 =
      combine op a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat ∧
      regs op 12 = bit.toNat := ⟨rfl,rfl⟩
  have finish := next.then_tail image (by decide) (code.compare (regs rv))
  refine ((frame rv).put 10 _ (by decide)).answer layout image finish ?_
  change (if regs rv 10 = regs rv 12 then 1 else 0) = _
  simp only [(fields rv).1, (fields rv).2, word_eq]
  split <;> rename_i hEq
  · rw [beq_iff_eq.mpr hEq]; rfl
  rw [beq_eq_false_iff_ne.mpr hEq]; rfl

theorem ClaimCode.check (code : ClaimCode (loadLinked text 0) policy source)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1004) w m)
    (live : Active domain v w pc m) (zero : w 10 = 0)
    (span : Pair.Span domain v m 544 p xs) (value : readLE m 1 (base v+543) = bit.toNat) :
    Answer text domain s v pc m (xs == ReleaseWords.predicate bit) := by
  let t := put (put w 11 xs.length) 12 8
  have := live.stack.top
  have := live.stack.fits 2
  have next : Link.AtPC text domain s (fuel+3)
      (if xs.length ≠ 8 then policy+886 else policy+1007) t m := by
    apply hit.then_segment image (by decide)
    rw [code.size, live.sp,
      show rv.plus (base v) 552 = base v+544+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega)) span.size ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have keep : Preserved w t :=
    (Preserved.put_reg w 11 xs.length rfl).trans (.put_reg _ 12 8 rfl)
  have frame := live.keep keep (fun _ _ _ => rfl)
  by_cases width : xs.length = 8
  · rw [if_neg (by omega)] at next
    exact code.word layout image next frame span width value
  rw [if_pos width] at next
  have ne : xs ≠ ReleaseWords.predicate bit := by
    intro eq
    apply width
    rw [eq]
    cases bit <;> rfl
  rw [beq_eq_false_iff_ne.mpr ne]
  exact frame.toFrame.answer layout image next zero

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
