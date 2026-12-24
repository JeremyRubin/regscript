import PolicyDataLiteral
import SourceRegisterResident

/-! The source is selected by the dirty mask. A clean cell points
  into the resident workspace, even when the cell is empty. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v t : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs xs : List UInt8} {work : Work}
  {workspace width d mask : Nat}

structure RegisterSource (domain : Nat → Prop) (m : RAM) (d workspace width : Nat)
    (sel : UInt8) (xs : List UInt8) : Prop where
  valid : sel.toNat < 15
  flags : Mapped domain 2 (d+1874)
  clean : (readLE m 2 (d+1874)).testBit sel.toNat = false
  length : readLE m 2 (workspace+2016+2*sel.toNat) = xs.length
  fits : xs.length ≤ width
  value : SourceOp.Borrow domain m (CellWrite.residentPtr workspace width sel.toNat) xs

theorem RegisterSource.inside (src : RegisterSource domain m d workspace width sel xs) :
    let ptr := CellWrite.residentPtr workspace width sel.toNat
    workspace ≤ ptr ∧ ptr+xs.length ≤ workspace+(4080+15*width) := by
  have := CellWrite.residentBound (width := width) src.valid
  have := src.fits
  unfold CellWrite.residentPtr
  omega

theorem Read.register
    (call : Read domain v t pc policy sel (verifyRAM v len (sel::bs) m))
    (release : Linked text bytes policy operand source writer cell)
    (registers : SourceOp.RegisterCode (loadLinked text 0) source)
    (next : Link.AtPC text domain s fuel source t (verifyRAM v len (sel::bs) m))
    (data : VerifyMachine domain v (verifyRAM v len (sel::bs) m) work)
    (below : v 11+24 ≤ v 10)
    (ws : Workspace domain v m d mask workspace width)
    (src : RegisterSource domain m d workspace width sel xs) :
    AtSpan text domain s v pc policy writer (verifyRAM v len (sel::bs) m) work
      (CellWrite.residentPtr workspace width sel.toNat) xs := by
  have := ws.location
  have := ws.gap
  have := call.stack.top
  have := data.room
  have := call.target
  have route := release.select.first release.image next call.args
  rw [SourceOp.firstBlock, if_pos src.valid] at route
  have pool : readLE (verifyRAM v len (sel::bs) m) 8 (t 10+352) = d := by
    rw [call.target]
    exact (read_same _ _ fun k lo hi =>
      verifyRAM.keep call.stack (by omega) (by omega)).trans ws.pool
  have flags : readLE (verifyRAM v len (sel::bs) m) 2 (d+1874) = readLE m 2 (d+1874) :=
    read_same _ _ fun k lo hi => verifyRAM.keep call.stack (by omega) (by omega)
  have live : d ≠ 0 := by rw [← pool, call.target]; exact data.packed
  obtain ⟨_, _, fields, _, hit⟩ := registers.select release.image route call.args src.valid
    (fun k lo hi => data.mapped k (by omega) (by omega)) pool live (by omega) src.flags flags
  rw [src.clean, if_neg (by decide)] at hit
  have same (k : Nat) (lo : workspace ≤ k) (hi : k < workspace+(4080+15*width)) :
      verifyRAM v len (sel::bs) m k = m k := verifyRAM.keep call.stack (by omega) (by omega)
  have arena : SourceOp.Workspace domain (verifyRAM v len (sel::bs) m) (t 10) workspace width := by
    rw [call.target]
    refine ⟨fun k lo hi => data.mapped k lo (by omega), ?_, ws.limit, ws.storage,
      (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans ws.size,
      ws.positive, ws.bound⟩
    exact (read_same _ _ fun k lo hi =>
      verifyRAM.keep call.stack (by omega) (by omega)).trans ws.pointer
  have := src.valid
  have back := registers.resident release.image hit call.args fields src.valid arena
    ((read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans src.length) src.fits
  obtain ⟨low, high⟩ := src.inside
  have borrowed := src.value.keep (a := verifyRAM v len (sel::bs) m)
    (fun k lo hi => same k (by omega) (by omega))
  exact call.found release.move.handler release.move.entry.toLayout release.image data back
    (borrowed.stored (by rw [call.out]; omega)) (by unfold SourceOp.MeterClear; omega)

/-- Charge for the bytes in the source before storing its length
    and value. The writer's memmove permits identical registers. -/
theorem Linked.register (release : Linked text bytes policy operand source writer cell)
    (registers : SourceOp.RegisterCode (loadLinked text 0) source)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 21)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain 0x1b078 bytes m)
    (safe : 0x1b078+bytes.length ≤ base v ∨ v 2 ≤ 0x1b078)
    (ws : Workspace domain v m d mask workspace width)
    (small : v 13 < 15) (ordinary : 2 ^ v 13 &&& mask = 0)
    (src : RegisterSource domain m d workspace width sel xs) :
    let ptr := CellWrite.residentPtr workspace width sel.toNat
    if work.remaining.toNat < VM.units xs.length then
      Answer text domain s v pc (spanRAM v (verifyRAM v len (sel::bs) m) ptr xs.length) false
    else ∃ w : Registers, w 2 = base v ∧
      let z := charged v m len (sel::bs) work ptr xs.length
      let final := CellWrite.residentRAM (CellWrite.saved w z) workspace width (v 13) ptr xs.length
      Link.ThroughMoves text domain (Copied text domain v pc final (workspace+2016+2*v 13)
        (CellWrite.residentPtr workspace width (v 13)) xs) s := by
  obtain ⟨_, t, call, next, fields⟩ := release.move.enter release.image hit stack kind data
    header above below wire input apart rom safe
  have span := call.register release registers next fields below ws src
  dsimp only
  split
  · rename_i short
    unfold AtSpan at span
    dsimp only at span
    rw [if_pos short] at span
    exact span
  have := stack.top
  have := ws.gap
  have := ws.location
  obtain ⟨low, high⟩ := src.inside
  exact span.resident release.move.handler release.move.entry.toLayout release.store release.image
    ws data below small src.fits ordinary (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
