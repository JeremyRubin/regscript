import PolicyDataResident
import SourceSelect

/-! Compose the full policy call for any of the sixteen one-byte
  literals. Read the actual constant table and copy its byte into the
  selected ordinary register, with one unit of work charged. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}

variable {workspace width d mask : Nat}

structure Linked (text bytes : List Nat) (policy operand source writer cell : Nat) : Prop where
  image : Link.Image text
  move : Handler text bytes 0x1b078 policy operand source writer
  select : SourceOp.Code (loadLinked text 0) source
  constants : SourceOp.Data bytes
  store : Writer (loadLinked text 0) writer cell

theorem Linked.literal (release : Linked text bytes policy operand source writer cell)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 21)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain 0x1b078 bytes m)
    (safe : 0x1b078+bytes.length ≤ base v-64 ∨ v 10+360 ≤ 0x1b078)
    (lo : 16 ≤ sel.toNat) (hi : sel.toNat < 32)
    (ws : Workspace domain v m d mask workspace width)
    (small : v 13 < 15) (ordinary : 2 ^ v 13 &&& mask = 0) :
    let i := sel.toNat-16
    if work.remaining.toNat = 0 then
      Answer text domain s v pc (spanRAM v (verifyRAM v len (sel::bs) m) (0x1b2bc + i) 1) false
    else ∃ w : Registers, w 2 = base v ∧
      let z := charged v m len (sel::bs) work (0x1b2bc + i) 1
      let final := CellWrite.residentRAM (CellWrite.saved w z) workspace width (v 13) (0x1b2bc + i) 1
      Link.ThroughMoves text domain (Copied text domain v pc final (workspace+2016+2*v 13)
        (CellWrite.residentPtr workspace width (v 13)) [i.toUInt8]) s := by
  have := stack.top
  have := release.constants.size
  obtain ⟨_, t, call, next, fields⟩ := release.move.enter release.image hit stack kind data
    header above below wire input apart rom (by omega)
  have route := release.select.first release.image next call.args
  rw [SourceOp.firstBlock, if_neg (show ¬ sel.toNat < 15 by omega), if_pos (And.intro lo hi)] at route
  have back := release.select.small release.image route call.args lo hi
  have tables := release.constants.tables (m := verifyRAM v len (sel::bs) m) (domain := domain)
    ⟨rom.mapped, fun j hj => (verifyRAM.keep stack (by omega) (by omega)).trans (rom.bytes j hj)⟩
  have value := tables.small (sel.toNat-16) (by omega)
  have live := value.stored (v := t) (by rw [call.out, List.length_singleton]; omega)
  have span := call.found (xs := [(sel.toNat-16).toUInt8]) release.move.handler
    release.move.entry.toLayout release.image fields back live
    (by unfold SourceOp.MeterClear; rw [call.target, List.length_singleton]; omega)
  have unit : VM.units [(sel.toNat-16).toUInt8].length = 1 := by
    rw [List.length_singleton]; decide
  dsimp only
  split
  · rename_i short
    unfold AtSpan at span
    dsimp only at span
    rw [if_pos (show work.remaining.toNat < VM.units [(sel.toNat-16).toUInt8].length by
      omega)] at span
    exact span
  exact span.resident release.move.handler release.move.entry.toLayout release.store release.image
    ws data below small ws.positive ordinary (by rw [List.length_singleton]; omega)
    (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
