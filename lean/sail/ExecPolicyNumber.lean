import ExecPolicyNumberFold

/-! Registers and banks require eight bytes, zero literals bypass
  the span, and all other numeric operands require exactly one byte. -/
namespace RegScript.RV64.SailProof.PolicyOp.Number

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t : Registers} {m : RAM} {s : Cpu} {text : List Nat}
  {pc policy fuel i : Nat} {side : Bool} {sel : UInt8} {xs : Bytes}

private theorem selector (sel : UInt8) :
    rv.mask (rv.signed 8 sel.toNat) 255 = sel.toNat ∧
    (rv.signedKey (rv.signed 8 sel.toNat) ≥ rv.signedKey 64 ↔
      64 ≤ sel.toNat ∧ sel.toNat < 128) ∧
    (rv.mask sel.toNat 240 = 32 ↔ 32 ≤ sel.toNat ∧ sel.toNat < 48) :=
  (show ∀ i : Fin 256, rv.mask (rv.signed 8 i.val) 255 = i.val ∧
    (rv.signedKey (rv.signed 8 i.val) ≥ rv.signedKey 64 ↔ 64 ≤ i.val ∧ i.val < 128) ∧
    (rv.mask i.val 240 = 32 ↔ 32 ≤ i.val ∧ i.val < 48) by decide +kernel) sel.toFin

private theorem numeric (sel : UInt8) (xs : Bytes) :
    ReleaseWords.numeric sel xs =
      if sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat < 128 then
        if xs.length = 8 then some (VM.unsigned xs.reverse).toUInt64 else none
      else if 32 ≤ sel.toNat ∧ sel.toNat < 48 then some 0
      else if xs.length = 1 then some (VM.unsigned xs.reverse).toUInt64 else none := by
  by_cases strict : sel.toNat < 15 ∨ 64 ≤ sel.toNat ∧ sel.toNat < 128
  · by_cases ok : xs.length = 8 <;> simp [ReleaseWords.numeric, strict, ok, guard]
  by_cases zero : 32 ≤ sel.toNat ∧ sel.toNat < 48
  · simp [ReleaseWords.numeric, strict, zero]
  by_cases ok : xs.length = 1 <;> simp [ReleaseWords.numeric, strict, zero, ok, guard]

theorem ReadCode.convert {site : Site}
    (code : ReadCode (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site.entry w m)
    (top : w 2+site.slot < 2^64) (mapped : Mapped domain 1 (w 2+site.slot))
    (tag : readLE m 1 (w 2+site.slot) = sel.toNat) (input : Input domain (w 2) site.span m i xs) :
    Converted text domain s w site m (ReleaseWords.numeric sel xs) := by
  let t := tagged w sel.toNat
  have keep : Preserved w t :=
    ((Preserved.put_reg _ _ _ rfl).trans (.put_reg _ _ _ rfl)).trans (.put_reg _ _ _ rfl)
  obtain ⟨low, signed, literal⟩ := selector sel
  have digits : t 10 = sel.toNat := low
  have step : Link.AtPC text domain s (fuel+4)
      (if sel.toNat < 15 then site.wide else site.entry+4) t m := by
    apply hit.then_segment image (by decide)
    rw [code.tag, show rv.plus (w 2) site.slot = w 2+site.slot from Nat.mod_eq_of_lt top]
    refine Link.Reaches.load mapped tag ?_
    dsimp only
    rw [show tagged w sel.toNat 10 = sel.toNat from digits]
    split <;> exact Link.Reaches.tail _ _ _ _
  rw [numeric]
  by_cases reg : sel.toNat < 15
  · rw [if_pos reg] at step
    rw [if_pos (Or.inl reg)]
    exact code.read true image step keep input
  rw [if_neg reg] at step
  have bank := code.bank t
  change (rv.signedKey (t 11) ≥ rv.signedKey 64 ↔ _) at signed
  dsimp only at bank
  have held := keep.trans (.put_reg t 12 64 rfl)
  by_cases full : 64 ≤ sel.toNat ∧ sel.toNat < 128
  · rw [if_pos (signed.mpr full)] at bank
    rw [if_pos (Or.inr full)]
    exact code.read true image (step.then_tail image (by decide) bank) held input
  rw [if_neg (mt signed.mp full)] at bank
  rw [if_neg (not_or.mpr ⟨reg,full⟩)]
  have next := step.then_tail image (by decide) bank
  let u := put t 12 64
  have test := code.literal u
  have mask : masked u 10 = 32 ↔ 32 ≤ sel.toNat ∧ sel.toNat < 48 := by
    change rv.mask (t 10) 240 = 32 ↔ _
    rw [digits, literal]
  dsimp only at test
  have kept : Preserved w (masked u) :=
    (held.trans (.put_reg _ _ _ rfl)).trans (.put_reg _ _ _ rfl)
  by_cases zero : 32 ≤ sel.toNat ∧ sel.toNat < 48
  · rw [if_neg (fun ne => ne (mask.mpr zero))] at test
    rw [if_pos zero]
    exact ⟨_, _, kept, (next.then_tail image (by decide) test).then_tail image
      (by decide) (code.zero _)⟩
  rw [if_pos (mt mask.mp zero)] at test
  rw [if_neg zero]
  exact code.read false image (next.then_tail image (by decide) test) kept input

theorem Code.run (code : Code (loadLinked text 0) policy side)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy + if side then 596 else 78) w m)
    (active : Active domain v w pc m) (tag : readLE m 1 (base v+576) = sel.toNat)
    (span : Pair.Span domain v m 16 i xs) :
    match ReleaseWords.numeric sel xs with
    | none => Answer text domain s v pc m false
    | some x => ∃ n t, Frame domain v t pc m ∧ t 8 = v 10 ∧ t 9 = v 13 ∧ t 18 = v 12 ∧
        (if side then t 20 = w 20 else t 19 = v 11) ∧ t (if side then 10 else 20) = x.toNat ∧
        Link.AtPC text domain s n (policy + if side then 932 else 585) t m := by
  have := active.stack.top
  have := active.stack.fits 2
  have input : Input domain (w 2) 16 m i xs := by
    rw [active.sp]
    exact ⟨by omega, fun k lo hi => active.stack.mapped k (by omega) (by omega),
      span.pointer, span.size, span.value⟩
  have result := code.convert image hit
    (by change w 2+576 < 2^64; rw [active.sp]; omega)
    (by
      change Mapped domain 1 (w 2+576)
      rw [active.sp]
      exact fun k lo hi => active.stack.mapped k (by omega) (by omega))
    (sel := sel) (by rw [active.sp]; exact tag) input
  cases eq : ReleaseWords.numeric sel xs with
  | none =>
    rw [eq] at result
    obtain ⟨_, t, saved, atFail⟩ := result
    exact (active.toFrame.keep saved (fun _ _ _ => rfl)).abort layout image atFail
  | some x =>
    rw [eq] at result
    obtain ⟨n, t, saved, atDone⟩ := result
    have held : Active domain v t pc m := active.keep saved (fun _ _ _ => rfl)
    cases side
    · exact ⟨n, _, held.toFrame.put 20 x.toNat (by decide), held.machine, held.dest,
        held.kind, held.reader, rfl, atDone⟩
    exact ⟨n, _, held.toFrame.put 10 x.toNat (by decide), held.machine, held.dest,
      held.kind, saved 20 rfl, rfl, atDone⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Number
