import PolicyDataLiteral

/-! The zero selectors share a constant byte span. The linked length
  table chooses how many bytes to charge for and copy, including zero. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}
  {workspace width d mask : Nat}

theorem Linked.zero (release : Linked text bytes policy operand source writer cell)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 21)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain 0x1b078 bytes m)
    (safe : 0x1b078+bytes.length ≤ base v-64 ∨ v 10+360 ≤ 0x1b078)
    (lo : 32 ≤ sel.toNat) (hi : sel.toNat < 48)
    (ws : Workspace domain v m d mask workspace width)
    (small : v 13 < 15) (ordinary : 2 ^ v 13 &&& mask = 0)
    (fits : RestrictedC.zeroLength sel.toNat ≤ width) :
    let xs := List.replicate (RestrictedC.zeroLength sel.toNat) (0 : UInt8)
    if work.remaining.toNat < VM.units xs.length then
      Answer text domain s v pc (spanRAM v (verifyRAM v len (sel::bs) m) 0x1b2cc xs.length) false
    else ∃ w : Registers, w 2 = base v ∧
      let z := charged v m len (sel::bs) work 0x1b2cc xs.length
      let final := CellWrite.residentRAM (CellWrite.saved w z) workspace width (v 13)
        0x1b2cc xs.length
      Link.ThroughMoves text domain (Copied text domain v pc final (workspace+2016+2*v 13)
        (CellWrite.residentPtr workspace width (v 13)) xs) s := by
  have := stack.top
  have := release.constants.size
  obtain ⟨_, t, call, next, fields⟩ := release.move.enter release.image hit stack kind data
    header above below wire input apart rom (by omega)
  have route := release.select.select release.image next call.args
  rw [SourceOp.block, if_neg (show ¬sel.toNat < 15 by omega),
    if_neg (show ¬(16 ≤ sel.toNat ∧ sel.toNat < 32) by omega),
    if_pos (And.intro lo hi)] at route
  have tables := release.constants.tables (m := verifyRAM v len (sel::bs) m) (domain := domain)
    ⟨rom.mapped, fun j hj => (verifyRAM.keep stack (by omega) (by omega)).trans (rom.bytes j hj)⟩
  have back := release.select.zeroSpan release.image route call.args
    (fun k low high => by rw [call.target] at low high; exact fields.mapped k (by omega) (by omega))
    (by rw [call.target]) fields.packed tables
  have bound := RestrictedC.zeroLength_bound sel.toNat
  have live := (tables.zeroSpan _ bound).stored (v := t)
    (by rw [call.out, List.length_replicate]; omega)
  have span := call.found release.move.handler release.move.entry.toLayout release.image fields
    (by rw [List.length_replicate]; exact back) live
    (by unfold SourceOp.MeterClear; rw [call.target, List.length_replicate]; omega)
  dsimp only
  split
  · rename_i short
    unfold AtSpan at span
    dsimp only at span
    rw [if_pos short] at span
    exact span
  exact span.resident release.move.handler release.move.entry.toLayout release.store release.image
    ws data below small (by rw [List.length_replicate]; exact fits) ordinary
    (by rw [List.length_replicate]; omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
