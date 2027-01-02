import ExecSlicePadCopy

/-! The common memset may have size zero. All ABI-preserving returns
  lead to the bit loop or, in byte mode, to the stack writer. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {text : List Nat} {domain : Nat → Prop} {v w : Registers} {s : Cpu}
  {pc slice fuel p pos width pad len : Nat} {m : RAM} {data : Bytes} {mode : Bool}

theorem PadCode.run (code : PadCode (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+257) w m) (active : Active domain v w pc m)
    (bytesReg : w 23 = mode.toNat) (widthReg : w 18 = width) (padReg : w 19 = pad)
    (lengthReg : w 20 = len) (offsetReg : w 22 = pos)
    (startReg : w 21 = pos*(if mode then 8 else 1))
    (bitsReg : w 25 = len*(if mode then 8 else 1))
    (pointer : readLE m 8 (base v+256) = p) (borrow : SourceOp.Borrow domain m p data)
    (apart : data.length ≠ 0 → p+data.length ≤ base v ∨ v 2 ≤ p)
    (fits : pos*(if mode then 8 else 1)+len*(if mode then 8 else 1) ≤ 8*data.length)
    (small : data.length ≤ 520) (widthBound : width ≤ 255) (bitsBound : len ≤ 255)
    (padEq : pad = width - VM.units (len*(if mode then 8 else 1)))
    (room : VM.units (len*(if mode then 8 else 1)) ≤ width) :
    Link.ThroughMemory text domain
      (Padded text domain v pc slice m mode width pad len pos data) s := by
  have := active.stack.top
  have := active.stack.fits 2
  have bound : pad ≤ width := by omega
  let u := put (fillArgs rv w) 1 (address (slice+262))
  have args := hit.then_tail image (by decide) (code.fill rv w)
  have call : Link.AtPC text domain s (fuel+3+2) 49153 u m :=
    args.then_tail image (by decide) (Replay.direct_call code.memset _)
  have held : Active domain v u pc m := by
    unfold u fillArgs
    iterate 4 refine Active.put ?_ _ _ (by decide)
    exact active
  have target : u 10 = base v := by
    change rv.plus (w 2) 8 = _
    exact active.buffer
  have zero : u 11 = 0 := rfl
  have count : u 12 = pad := by
    change rv.plus (w 19) 0 = _
    rw [padReg]
    exact Nat.mod_eq_of_lt (by omega)
  have abi : Link.FillCall domain u (slice+262) :=
    ⟨rfl, by omega, fun i lo hi => active.stack.scratch i (by omega) (by omega)⟩
  refine .fill call abi ?_
  intro back t ready cover regs
  rw [target, zero, count] at cover
  let a := Link.fillBytes m (base v) 0 pad
  have keep (i : Nat) (away : i < base v ∨ base v+pad ≤ i) : a i = m i :=
    if_neg (by omega)
  have live : Active domain v t pc a := held.host regs (fun i lo hi => keep i (by omega))
  have size : t 18 = width := (regs 18 (by decide) rfl).trans widthReg
  have padding : t 19 = pad := (regs 19 (by decide) rfl).trans padReg
  have bytes : t 23 = mode.toNat := (regs 23 (by decide) rfl).trans bytesReg
  have stable : ∀ i, i < base v ∨ base v+width ≤ i → a i = m i :=
    fun i away => keep i (by omega)
  have zeros : SourceOp.Borrow domain a (base v) (List.replicate pad 0) :=
    active.stack.zeroPrefix (by omega)
  have branch : Link.AtPC text domain back 1 (if mode then slice+263 else slice+289) t a := by
    apply image.segment (by decide) ready cover
    rw [code.mode, bytes]
    cases mode <;> exact Link.Reaches.tail _ _ _ _
  cases mode with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at startReg bitsReg
    exact .done ⟨_, t, a, live, size, stable, padding, (regs 21 (by decide) rfl).trans startReg,
      (regs 25 (by decide) rfl).trans bitsReg, zeros, branch⟩
  | true =>
    have length : t 20 = len := (regs 20 (by decide) rfl).trans lengthReg
    have offset : t 22 = pos := (regs 22 (by decide) rfl).trans offsetReg
    have test := code.empty t
    rw [length] at test
    by_cases empty : len = 0
    · rw [if_pos empty] at test
      have done := branch.then_tail image (by decide) test
      refine .done ⟨_, t, a, live, size, stable, ?_, done⟩
      simpa only [empty, List.take_zero, List.append_nil] using zeros
    rw [if_neg empty] at test
    have next := branch.then_tail image (by decide) test
    simp only [↓reduceIte, VM.units] at fits padEq room
    have disjoint := apart (by omega)
    have value : SourceOp.Borrow domain a p data :=
      borrow.keep fun i lo hi => keep i (by omega)
    have ptr : readLE a 8 (base v+256) = p :=
      (read_same _ _ (fun i lo hi => keep i (by omega))).trans pointer
    exact code.copySpan image next live size padding length offset ptr value disjoint small
      (by omega) widthBound (by omega) zeros stable

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
