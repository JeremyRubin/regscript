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
  ∃ n t a, Active domain v t pc a ∧ t 18 = width ∧
    (∀ i, i < base v ∨ base v+width ≤ i → a i = m i) ∧
    if mode then
      SourceOp.Borrow domain a (base v) (List.replicate pad 0 ++ (data.drop pos).take len) ∧
      Link.AtPC text domain back n (slice+323) t a
    else
      t 19 = pad ∧ t 21 = pos ∧ t 25 = len ∧
      SourceOp.Borrow domain a (base v) (List.replicate pad 0) ∧
      Link.AtPC text domain back n (slice+289) t a

variable {text : List Nat} {domain : Nat → Prop} {v w : Registers} {s : Cpu}
  {pc slice fuel p pos width pad len : Nat} {m a : RAM} {data : Bytes}

theorem PadCode.copySpan (code : PadCode (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+264) w a)
    (active : Active domain v w pc a) (widthReg : w 18 = width) (padReg : w 19 = pad)
    (lengthReg : w 20 = len) (offsetReg : w 22 = pos)
    (pointer : readLE a 8 (base v+256) = p) (borrow : SourceOp.Borrow domain a p data)
    (apart : p+data.length ≤ base v ∨ v 2 ≤ p)
    (small : data.length ≤ 520) (fits : pos+len ≤ data.length) (bound : width ≤ 255) (extent : pad+len = width)
    (zeros : SourceOp.Borrow domain a (base v) (List.replicate pad 0))
    (unchanged : ∀ i, i < base v ∨ base v+width ≤ i → a i = m i) :
    Link.ThroughMemory text domain (Padded text domain v pc slice m true width pad len pos data) s := by
  have := active.stack.top
  have := active.stack.fits 2
  have := borrow.room
  let t := copyArgs rv w p
  have args : Link.AtPC text domain s (fuel+8) (slice+272) t a := by
    apply hit.then_segment image (by decide)
    rw [code.copy, active.pointer]
    exact Link.Reaches.load (fun i lo hi => active.stack.scratch i (by omega) (by omega))
      pointer (Link.Reaches.tail _ _ _ _)
  let u := put t 1 (address (slice+274))
  have call : Link.AtPC text domain s (fuel+8+2) 49152 u a :=
    args.then_tail image (by decide) (Replay.direct_call code.memcpy _)
  have held : Active domain v u pc a := by
    unfold u t copyArgs
    iterate 9 refine Active.put ?_ _ _ (by decide)
    exact active
  have target : u 10 = base v+pad := by
    change rv.plus (rv.plus (w 2) 8) (w 19) = _
    rw [active.buffer, padReg]
    exact Nat.mod_eq_of_lt (by omega)
  have source : u 11 = p+pos := by
    change rv.plus p (rv.right (rv.left (w 22) 32) 32) = _
    rw [offsetReg, zext (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have count : u 12 = len := by
    change rv.right (rv.left (w 20) 32) 32 = _
    rw [lengthReg, zext (by omega)]
  have abi : Link.CopyCall domain u (slice+274) := by
    refine ⟨⟨rfl, by omega, fun i lo hi => active.stack.scratch i (by omega) (by omega),
      by omega, fun i lo hi => borrow.mapped i (by omega) (by omega)⟩, by omega⟩
  refine .copy call abi ?_
  intro back r ready cover regs
  rw [target, source, count] at cover
  let out := Link.moveBytes a (base v+pad) (p+pos) len
  have keep (i : Nat) (away : i < base v ∨ base v+width ≤ i) : out i = a i :=
    if_neg (by omega)
  have active' : Active domain v r pc out := held.host regs (fun i lo hi => keep i (by omega))
  have resume : Link.AtPC text domain back 1 (slice+323) r out := by
    apply image.segment (by decide) ready cover
    rw [code.resume]
    exact Link.Reaches.tail _ _ _ _
  have size : ((data.drop pos).take len).length = len := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have payload := active.stack.copied zeros (borrowSpan borrow fits) (by omega)
  rw [size] at payload
  exact .done ⟨_, r, out, active', (regs 18 (by decide) rfl).trans widthReg,
    fun i away => (keep i away).trans (unchanged i away), payload, resume⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
