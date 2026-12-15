import RegScript.NanoReceipt
import RegScript.NanoArithmetic
import RegScript.NanoBytes
import RegScript.CSourceReleasePublic

namespace RegScript.NanoBase.Pooled
open Arithmetic PooledEntry

private def le (a b : Nat) := !(lt b a)

private theorem le_eq (a b : Nat) : le a b = decide (a ≤ b) := by
  by_cases h : b < a <;> simp [le, h, show a ≤ b ↔ ¬ b < a by omega]

private def item (n : Nat) := add n (if lt n 253 then 1 else if le n 65535 then 3 else 5)

private def physical (e : Input) :=
  add (add (add (add 1 (item e.stream.length)) (item e.transmittedLength))
    (item e.control.length)) (e.annex.elim 0 fun a => item a.length)

private theorem physical_eq (e : Input) : physical e = e.physical := by
  simp only [physical, item, lt_eq, le_eq, add_eq, decide_eq_true_eq]
  rfl

private def marker (b : UInt8) (bytes : Bytes) := bytes.head?.any fun h => byteEq h b

private theorem marker_eq (b : UInt8) (bytes : Bytes) : marker b bytes = (bytes.head? == some b) := by
  cases bytes <;> simp [marker, byteEq_eq]

def admissible (e : Input) (ticks : UInt32) :=
  le (physical e) 4000000 && le e.decoded.length 4000000 &&
    e.annex.all (marker 0x50) && le e.control.length 4097 && e.control.length % 32 == 1 &&
    marker 0xdb e.control && le ticks.toNat 16000000 && le e.decoded.length (physical e <<< 4)

theorem admissible_eq (e : Input) (ticks : UInt32) : admissible e ticks = e.admissible ticks := by
  have fn : marker 80 = (fun bs => bs.head? == some 80) := funext (marker_eq 80)
  simp only [admissible, fn, le_eq, physical_eq, marker_eq, Nat.shiftLeft_eq]
  simp only [Input.admissible, Nat.mul_comm (e.physical)]
  rfl

private def atEntry (decoded : Nat) (ticks : UInt32) : Option Receipt :=
  let cost := add decoded 7 / 8
  if lt ticks.toNat cost then none else
    some { spent := cost.toUInt32, remaining := (sub ticks.toNat cost).toUInt32 }

private theorem atEntry_eq (decoded : Nat) (ticks : UInt32) :
    atEntry decoded ticks = PooledEntry.atEntry decoded ticks := by
  rw [PooledEntry.atEntry_eq]
  simp only [atEntry, Compute.entry, add_eq, lt_eq, decide_eq_true_eq, sub_eq]
  by_cases enough : (decoded + 7)/8 ≤ ticks.toNat
  · have fits := ticks.toNat_lt
    have cost := UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt enough fits)
    have ordered : ((decoded+7)/8).toUInt32 ≤ ticks := by simpa [UInt32.le_iff_toNat_le, cost] using enough
    simp only [Nat.not_lt_of_ge enough, enough, ↓reduceIte]
    congr 2
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub_of_le _ _ ordered, cost]
    apply UInt32.toNat_ofNat_of_lt'
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) ticks.toNat_lt
  · simp [enough, Nat.lt_of_not_ge enough]

private def receipt (initial : Receipt) (s : ReleaseMachine.State) : Receipt :=
  { spent := ReceiptProgram.spent initial.spent initial.remaining s.remaining
    remaining := s.remaining.toUInt32, dispatches := s.dispatched.toUInt32
    hashCalls := s.hashCalls.toUInt32, hashBlocks := s.hashBlocks.toUInt32 }

private theorem receipt_eq : receipt = ReleaseInterpreter.bodyReceipt := by
  funext initial s
  simp [receipt, ReleaseInterpreter.bodyReceipt, ReceiptProgram.spent_eq]

/-- The public transaction wrapper has already authenticated these items.
Entry still checks the physical budget before handing the body its balance. -/
def run (body : CSource.ReleasePublic.Body) (host : ReleaseMachine.Host)
    (items : List Bytes) (size : Nat) (ticks : UInt32) : Observation :=
  ((do
    let e ← CSource.ReleasePublic.unpack items (some size)
    guard (admissible e ticks)
    let initial ← atEntry e.decoded.length ticks
    let s ← body host e.decoded e.stream initial.remaining.toNat
    let out := receipt initial s
    return ⟨true, out.remaining, out⟩) : Option Observation).getD CSource.ReleasePublic.zero

theorem run_eq (body : CSource.ReleasePublic.Body) (host : ReleaseMachine.Host)
    (items : List Bytes) (size : Nat) (ticks : UInt32) :
    run body host items size ticks =
      CSource.ReleasePublic.pooled body host (fun _ _ _ => true) true items size (some ticks) := by
  unfold run CSource.ReleasePublic.pooled
  cases CSource.ReleasePublic.unpack items (some size) with
  | none => rfl
  | some e =>
    simp only [admissible_eq, atEntry_eq, receipt_eq]
    unfold PooledEntry.pooled verifyInput ReleaseInterpreter.bodyServices
    by_cases good : e.admissible ticks = true
    · simp [guard, good]
      cases PooledEntry.atEntry e.decoded.length ticks with
      | none => rfl
      | some i =>
        simp only [Option.bind_some]
        cases body host e.decoded e.stream i.remaining.toNat <;> rfl
    · simp [guard, good, failure]; rfl

end RegScript.NanoBase.Pooled
