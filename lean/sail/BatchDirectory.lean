import BatchDirect
import RegScript.ReleaseControl

/-! Relate addresses in the loaded directory to the offsets used
by the release decoder. In particular, aliases must compare their
body addresses, even if the routine IDs are ordered differently. -/
namespace RegScript.RV64.SailProof.Batch

open ReleaseControl

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The directory builder must supply the arity and return tables
and relocate both the current and the selected body by the same base. -/
structure Loaded (domain : Nat → Prop) (v : Registers) (m : RAM)
    (d p table start : Nat) (dir : ReleaseControl.Directory) (current : Option Nat) : Prop where
  routines : (arities dir).length ≤ dir.routines.length
  returns : (arities dir).length ≤ dir.returns.length
  count : Count domain v d (arities dir).length m
  defining : inDefinition v m = 0 ↔ current = none
  here : ∀ pos, current = some pos → p = start + pos
  lookup : ∀ (id n : UInt8), (arities dir)[id.toNat]? = some n →
    Arity domain v m d table id n ∧ Definition domain v m (table + 32 * id.toNat) ∧
    (current ≠ none → ∃ offset, dir.starts.2[id.toNat]? = some offset ∧
      readLE m 8 (table + 32 * id.toNat) = start + offset)

variable {domain : Nat → Prop} {v : Registers} {m : RAM} {d p table start : Nat}
  {dir : ReleaseControl.Directory} {current : Option Nat}

theorem Loaded.asTable (data : Loaded domain v m d p table start dir current) :
    Table domain v d p table m (arities dir) (callMarker dir current) := by
  refine ⟨data.count, ?_⟩
  intro id n found
  obtain ⟨fields, saved, pointer⟩ := data.lookup id n found
  refine ⟨fields, saved, ?_⟩
  cases defn : current with
  | none => simp [marker, data.defining.mpr defn, callMarker]
  | some pos =>
    have live : current ≠ none := by simp [defn]
    obtain ⟨offset, lookup, addr⟩ := pointer live
    have bit : inDefinition v m ≠ 0 := mt data.defining.mp live
    simp [marker, bit, data.here pos defn, addr, callMarker, lookup]

def frameStatus : Option ReleaseControl.Frame → Nat
  | none => 0
  | some (.ordinary .success) => 2
  | some _ => 1

def frameTail : Option ReleaseControl.Frame → Option Bytes
  | some (.special _ rest) => some rest
  | _ => none

def batchTail : Option (ReleaseBatch.Result ReleaseBatch.Batch) → Option Bytes
  | some (.parsed _ rest) => some rest
  | _ => none

theorem batch_status (dir : ReleaseControl.Directory) (current : Option Nat) (wire : Bytes) :
    frameStatus (batchFrame dir current wire) =
      readStatus (ReleaseBatch.read (arities dir) dir.cursorBanks (callMarker dir current) wire) ∧
    frameTail (batchFrame dir current wire) =
      batchTail (ReleaseBatch.read (arities dir) dir.cursorBanks (callMarker dir current) wire) := by
  unfold batchFrame
  cases ReleaseBatch.read (arities dir) dir.cursorBanks (callMarker dir current) wire with
  | none => exact ⟨rfl, rfl⟩
  | some result => cases result <;> exact ⟨rfl, rfl⟩

private theorem in_range {wire rest : Bytes} {call : ReleaseBatch.Call}
    (ok : ReleaseBatch.record (arities dir) dir.cursorBanks.length wire = some (call, rest)) :
    call.id < (arities dir).length := by
  cases wire with
  | nil => contradiction
  | cons id tail =>
    simp only [ReleaseBatch.record, bind, Option.bind_eq_some_iff, Prod.exists] at ok
    obtain ⟨n, selected, args, after, parsed, last⟩ := ok
    cases last
    exact (List.getElem?_eq_some_iff.mp selected).choose

theorem Loaded.direct_status (data : Loaded domain v m d p table start dir current)
    (restore : Bool) (wire : Bytes) (allowed : (!restore || current.isNone) = true) :
    frameStatus (directFrame dir current restore wire) =
      directStatus (callMarker dir current)
        (ReleaseBatch.record (arities dir) dir.cursorBanks.length wire) ∧
    frameTail (directFrame dir current restore wire) =
      directTail (callMarker dir current)
        (ReleaseBatch.record (arities dir) dir.cursorBanks.length wire) := by
  unfold directFrame
  cases read : ReleaseBatch.record (arities dir) dir.cursorBanks.length wire with
  | none => simp [guard, allowed, frameStatus, directStatus, frameTail, directTail]
  | some pair =>
    obtain ⟨call, rest⟩ := pair
    have valid := in_range read
    have body := Nat.lt_of_lt_of_le valid data.routines
    have mask := List.getElem?_eq_getElem (l := dir.returns) (Nat.lt_of_lt_of_le valid data.returns)
    cases mark : callMarker dir current call.id <;>
      simp [guard, allowed, body, mask, mark, directStatus, frameStatus, directTail, frameTail]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
