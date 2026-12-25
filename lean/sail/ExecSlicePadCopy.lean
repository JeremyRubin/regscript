import ExecSlicePadMemory

/-! The nonempty byte path loads the source pointer after the fill.
  Its disjoint source and destination spans permit memcpy. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Padded (text : List Nat) (domain : Nat → Prop) (v : Registers)
    (pc slice : Nat) (m : RAM) (mode : Bool) (width pad len pos : Nat) (data : Bytes)
    (back : Cpu) :=
  ∃ n t a, Active domain v t pc a ∧ t 19 = width ∧
    (∀ i, i < base v ∨ base v+width ≤ i → a i = m i) ∧
    if mode then
      SourceOp.Borrow domain a (base v) (List.replicate pad 0 ++ (data.drop pos).take len) ∧
      Link.AtPC text domain back n (slice+221) t a
    else
      t 20 = pad ∧ t 23 = pos ∧ t 24 = len ∧
      SourceOp.Borrow domain a (base v) (List.replicate pad 0) ∧
      Link.AtPC text domain back n (slice+187) t a

variable {text : List Nat} {domain : Nat → Prop} {v w : Registers} {s : Cpu}
  {pc slice fuel p pos width pad len : Nat} {m a : RAM} {data : Bytes}

theorem PadCode.copySpan (code : PadCode (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+179) w a)
    (active : Active domain v w pc a) (widthReg : w 19 = width) (padReg : w 20 = pad)
    (lengthReg : w 18 = len) (offsetReg : w 21 = pos)
    (pointer : readLE a 8 (base v+256) = p) (borrow : SourceOp.Borrow domain a p data)
    (apart : p+data.length ≤ base v ∨ v 2 ≤ p)
    (fits : pos+len ≤ data.length) (bound : width ≤ 255) (extent : pad+len = width)
    (zeros : SourceOp.Borrow domain a (base v) (List.replicate pad 0))
    (unchanged : ∀ i, i < base v ∨ base v+width ≤ i → a i = m i) :
    Link.ThroughMemory text domain (Padded text domain v pc slice m true width pad len pos data) s := by
  have := active.stack.top
  have := active.stack.fits 2
  have := borrow.room
  let t := copyArgs rv w p
  have args : Link.AtPC text domain s (fuel+5) (slice+184) t a := by
    apply hit.then_segment image (by decide)
    rw [code.copy, active.sp, show rv.plus (base v) 256 = base v+256 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega))
      pointer (Link.Reaches.tail _ _ _ _)
  let u := put t 1 (address (slice+186))
  have call : Link.AtPC text domain s (fuel+5+2) 49152 u a :=
    args.then_tail image (by decide) (Replay.direct_call code.memcpy _)
  have held : Active domain v u pc a := by
    unfold u t copyArgs
    iterate 6 refine Active.put ?_ _ _ (by decide)
    exact active
  have target : u 10 = base v+pad := by
    change rv.plus (rv.plus (w 2) 0) (w 20) = _
    rw [active.sp, padReg, show rv.plus (base v) 0 = base v from Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have source : u 11 = p+pos := by
    change rv.plus p (w 21) = _
    rw [offsetReg]
    exact Nat.mod_eq_of_lt (by omega)
  have count : u 12 = len := by
    change rv.plus (w 18) 0 = _
    rw [lengthReg]
    exact Nat.mod_eq_of_lt (by omega)
  have abi : Link.CopyCall domain u (slice+186) := by
    refine ⟨⟨rfl, by omega, fun i lo hi => active.stack.mapped i (by omega) (by omega),
      by omega, fun i lo hi => borrow.mapped i (by omega) (by omega)⟩, by omega⟩
  refine .copy call abi ?_
  intro back r ready cover regs
  rw [target, source, count] at cover
  let out := Link.moveBytes a (base v+pad) (p+pos) len
  have keep (i : Nat) (away : i < base v ∨ base v+width ≤ i) : out i = a i :=
    if_neg (by omega)
  have active' : Active domain v r pc out := held.host regs (fun i lo hi => keep i (by omega))
  have resume : Link.AtPC text domain back 1 (slice+221) r out := by
    apply image.segment (by decide) ready cover
    rw [code.resume]
    exact Link.Reaches.tail _ _ _ _
  have size : ((data.drop pos).take len).length = len := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have payload := active.stack.copied zeros (borrowSpan borrow fits) (by omega)
  rw [size] at payload
  exact .done ⟨_, r, out, active', (regs 19 (by decide) rfl).trans widthReg,
    fun i away => (keep i away).trans (unchanged i away), payload, resume⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
