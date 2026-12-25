import PolicyDataRegister

/-! Transfer MOVE into either register storage area. The exact RAM
  result retains the nested spills, the length, and the copied bytes.
  Preserved registers also set their bit in the dirty mask. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}

variable {workspace width shadow mask d dirty : Nat}

structure Writer (code : List Insn) (writer cell : Nat) : Prop where
  route : Batch.RegisterPath code writer cell
  layout : CellWrite.Layout code cell
  select : CellWrite.Select code cell
  resident : CellWrite.ResidentCode code cell
  shadow : CellWrite.ShadowCode code cell

structure Copied (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc : Nat)
    (a : RAM) (slot dst : Nat) (bs : List UInt8) (s : Cpu) : Prop where
  returned : Answer text domain s v pc a true
  length : readLE a 2 slot = bs.length
  bytes : ∀ i b, bs[i]? = some b → a (dst + i) = b

private theorem Write.copyBytes {dst : Nat} (arg : Write domain v w pc policy m p bs)
    (copy : ∀ i, i < bs.length → a (dst + i) = m (p + i)) :
    ∀ i b, bs[i]? = some b → a (dst + i) = b := by
  intro i b found
  rw [copy i (List.getElem?_eq_some_iff.mp found).choose]
  have value := arg.value.bytes i b found
  simp only [readLE, Nat.mul_zero, Nat.add_zero] at value
  exact UInt8.toNat_inj.mp value

theorem Write.resident (arg : Write domain v w pc policy m p bs)
    (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy)
    (store : Writer (loadLinked text 0) writer cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel cell w m)
    (args : CellWrite.Request domain w (policy+843) m (v 10) d (v 13) p bs.length mask)
    (data : CellWrite.Resident domain w m (v 10) workspace width)
    (source : bs.length ≠ 0 → CellWrite.Region domain w p bs.length)
    (ordinary : 2 ^ v 13 &&& mask = 0) (fits : bs.length ≤ width)
    (apart : workspace+4080+15*width ≤ base v ∨ v 2 ≤ workspace) :
    let z := CellWrite.residentRAM (CellWrite.saved w m) workspace width (v 13) p bs.length
    Link.ThroughMoves text domain (Copied text domain v pc z (workspace+2016+2*v 13)
      (CellWrite.residentPtr workspace width (v 13)) bs) s := by
  have run := store.resident.run store.layout store.select image hit args data source ordinary fits
  have keep : ∀ k, base v+576 ≤ k → k < v 2 →
      CellWrite.residentRAM (CellWrite.saved w m) workspace width (v 13) p bs.length k = m k := by
    intro k lo hi
    have := CellWrite.residentBound (width := width) args.small
    have := args.small
    rw [CellWrite.residentRAM.keep (by unfold CellWrite.residentPtr; omega) (by omega)]
    exact CellWrite.saved.keep args.room (by rw [arg.sp]; omega)
  exact (arg.returned code layout image run keep).map fun _ done =>
    ⟨done, CellWrite.residentRAM.length args.bound,
      arg.copyBytes (CellWrite.residentRAM.source args.small args.toStack source)⟩

theorem Write.preserved (arg : Write domain v w pc policy m p bs)
    (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy)
    (store : Writer (loadLinked text 0) writer cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel cell w m)
    (args : CellWrite.Request domain w (policy+843) m (v 10) d (v 13) p bs.length mask)
    (data : CellWrite.Shadow domain w m (v 10) d shadow dirty)
    (source : bs.length ≠ 0 → CellWrite.Region domain w p bs.length)
    (preserve : 2 ^ v 13 &&& mask ≠ 0)
    (apart : shadow+7830 ≤ base v ∨ v 2 ≤ shadow)
    (flags : d+1876 ≤ base v ∨ v 2 ≤ d+1874) :
    let z := CellWrite.shadowRAM (CellWrite.saved w m) d shadow (v 13) p bs.length dirty
    Link.ThroughMoves text domain (fun back =>
      Copied text domain v pc z (shadow+2*v 13) (CellWrite.payload shadow (v 13)) bs back ∧
      readLE z 2 (d+1874) = dirty ||| (2 ^ v 13)) s := by
  have run := store.shadow.run store.layout store.select image hit args data source preserve
  have keep : ∀ k, base v+576 ≤ k → k < v 2 →
      CellWrite.shadowRAM (CellWrite.saved w m) d shadow (v 13) p bs.length dirty k = m k := by
    intro k lo hi
    have := args.small
    have := args.bound
    rw [CellWrite.shadowRAM.keep (by unfold CellWrite.payload; omega) (by omega) (by omega)]
    exact CellWrite.saved.keep args.room (by rw [arg.sp]; omega)
  have bounded : dirty < 2^16 := by rw [← data.flags.value]; exact read_fits _ _ _
  exact (arg.returned code layout image run keep).map fun _ done =>
    ⟨⟨done, CellWrite.shadowRAM.length args.small args.bound data.separate,
      arg.copyBytes (CellWrite.shadowRAM.source args.small args.bound data.separate
        args.toStack source)⟩, CellWrite.mark.value bounded args.small⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
