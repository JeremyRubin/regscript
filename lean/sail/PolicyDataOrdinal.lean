import PolicyDataLiteral

/-! MOVE from the innermost loop ordinal. The source routine reads the
  active flag and, when set, returns the machine's own ordinal byte.
  This byte lies beyond the two debit words. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}
  {workspace width d mask : Nat}

variable (release : Linked text bytes policy operand source writer cell)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 21)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain 0x1b078 bytes m)
    (safe : 0x1b078+bytes.length ≤ base v ∨ v 2 ≤ 0x1b078)
    (index : sel.toNat = 48)

include release hit stack kind data header above below wire input apart rom safe index

private theorem Linked.readOrdinal :
    let a := verifyRAM v len (sel::bs) m
    if readLE m 1 (v 10+73) = 0 then Answer text domain s v pc a false
    else AtSpan text domain s v pc policy writer a work (v 10+72)
      [(readLE m 1 (v 10+72)).toUInt8] := by
  obtain ⟨_, t, call, next, fields⟩ := release.move.enter release.image hit stack kind data
    header above below wire input apart rom safe
  have route := release.select.select release.image next call.args
  rw [SourceOp.block, index] at route
  have := stack.top
  have := data.room
  have keep (k : Nat) :
      readLE (verifyRAM v len (sel::bs) m) 1 (v 10+k) = readLE m 1 (v 10+k) :=
    read_same _ _ fun j lo hi => verifyRAM.keep stack (by omega) (by omega)
  have back := release.select.loopIndex (flag := readLE m 1 (v 10+73)) release.image route call.args
    (by rw [call.target]; exact fun j lo hi => fields.mapped j (by omega) (by omega))
    (by rw [call.target]; exact keep 73)
  dsimp only
  split
  · rename_i inactive
    rw [if_pos inactive] at back
    exact call.finish (value := none) release.move.handler release.move.entry.toLayout
      release.image fields back
  rename_i active
  rw [if_neg active, call.target] at back
  have bound : readLE m 1 (v 10+72) < 256 := read_fits _ _ _
  have value : SourceOp.Borrow domain (verifyRAM v len (sel::bs) m) (v 10+72)
      [(readLE m 1 (v 10+72)).toUInt8] := by
    refine .one (by omega) (fun j lo hi => fields.mapped j (by omega) (by omega)) ?_
    rw [keep]
    simp [Nat.mod_eq_of_lt bound]
  exact call.found release.move.handler release.move.entry.toLayout release.image fields back
    (value.stored (by rw [call.out, List.length_singleton]; omega))
    (by unfold SourceOp.MeterClear; rw [call.target]; omega)

theorem Linked.ordinalInactive
    (inactive : readLE m 1 (v 10+73) = 0) :
    Answer text domain s v pc (verifyRAM v len (sel::bs) m) false := by
  have result := release.readOrdinal hit stack kind data header above below wire input apart
    rom safe index
  rwa [if_pos inactive] at result

theorem Linked.ordinal {i : Nat}
    (active : readLE m 1 (v 10+73) ≠ 0) (ord : readLE m 1 (v 10+72) = i)
    (ws : Workspace domain v m d mask workspace width)
    (small : v 13 < 15) (ordinary : 2 ^ v 13 &&& mask = 0) :
    let xs := [i.toUInt8]
    if work.remaining.toNat < VM.units xs.length then
      Answer text domain s v pc (spanRAM v (verifyRAM v len (sel::bs) m) (v 10+72) xs.length) false
    else ∃ w : Registers, w 2 = base v ∧
      let z := charged v m len (sel::bs) work (v 10+72) xs.length
      let final := CellWrite.residentRAM (CellWrite.saved w z) workspace width (v 13)
        (v 10+72) xs.length
      Link.ThroughMoves text domain (Copied text domain v pc final (workspace+2016+2*v 13)
        (CellWrite.residentPtr workspace width (v 13)) xs) s := by
  have span := release.readOrdinal hit stack kind data header above below wire input apart
    rom safe index
  rw [if_neg active, ord] at span
  dsimp only
  split
  · rename_i short
    unfold AtSpan at span
    dsimp only at span
    rw [if_pos short] at span
    exact span
  have := stack.top
  exact span.resident release.move.handler release.move.entry.toLayout release.store release.image
    ws data below small ws.positive ordinary (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
