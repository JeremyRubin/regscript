import RegScript.ExecutionTrace
import RegScript.ZstdPack
import RegScript.ZstdRetapeItem

/-! A single placement must cover both the matches of the fixed compressed
blocks and the reads of this execution. This concerns the compression
candidate. The raw commitment retains precedence in the enclosing host. -/
namespace RegScript.ExecutionReads

open Zstd
open PageSchedule (Valid Fits)
open WordEncoding (Byte)

def lastUse (result : Zstd.Result) (xs : List Nat) (page : Nat) : Nat :=
  max (Native.lastUse result.trace page) (PageRead.lastUse 0 xs page)

variable {bodyBytes : List Byte} {physical : Nat} {result : Zstd.Result}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host} {args : RegScript.Bytes}
  {remaining : Nat} {xs : List Nat}

/-- A well-formed replacement preserves the complete decode and execution
exactly when the underlying execution succeeds and the tape covers the
inclusive last use of every page. -/
theorem ActiveTrace.replacement_iff
    (trace : ActiveTrace ctx host result.output.toList args remaining xs)
    (ok : decodeWith wire (taggedItem bodyBytes) physical = some result)
    (large : 131072 < result.output.size) {tape : ByteArray}
    (fits : TapeFits result.output.size tape) (state : ReleaseMachine.State) :
    let count := (result.output.size + 2047) / 2048
    (decodeWith wire (taggedItem (retape bodyBytes tape)) physical = some result ∧
      activeRun ctx (some tape) host result.output.toList args remaining = some state) ↔
    Extensions.run ctx host result.output.toList args remaining = some state ∧
      (∀ x ∈ xs, x < result.output.size) ∧
      Valid 64 count (lastUse result xs) (unpackChoices wordRead tape count) := by
  obtain ⟨_, decoded, _⟩ := decode_retape ok large fits
  dsimp only
  rw [trace.accepted, Array.length_toList, decoded]
  have selected (b : Bool) : (if b then some result else none) = some result ↔ b := by
    cases b <;> simp
  have exactMatches := Native.matches_iff ok tape
  dsimp only at exactMatches
  rw [selected, exactMatches]
  unfold lastUse
  rw [PageRead.valid_max_iff]
  constructor
  · rintro ⟨matchesOk, exec, stop, checked⟩
    have bounds := PageRead.check_bounds checked
    exact ⟨exec, bounds, matchesOk, (PageRead.check_iff_valid tape xs bounds).mp ⟨stop, checked⟩⟩
  · rintro ⟨exec, bounds, matchesOk, readsOk⟩
    exact ⟨matchesOk, exec, (PageRead.check_iff_valid tape xs bounds).mpr readsOk⟩

/-- Feasibility for the exact same compressed blocks, same program
and same VM input. The backward direction uses the lowest free slot
and packs the choices, including padding of the final byte. -/
theorem ActiveTrace.feasible_iff
    (trace : ActiveTrace ctx host result.output.toList args remaining xs)
    (ok : decodeWith wire (taggedItem bodyBytes) physical = some result)
    (large : 131072 < result.output.size) (state : ReleaseMachine.State) :
    (∃ tape, TapeFits result.output.size tape ∧
      decodeWith wire (taggedItem (retape bodyBytes tape)) physical = some result ∧
      activeRun ctx (some tape) host result.output.toList args remaining = some state) ↔
    Extensions.run ctx host result.output.toList args remaining = some state ∧
      (∀ x ∈ xs, x < result.output.size) ∧
      Fits 64 ((result.output.size + 2047) / 2048) (lastUse result xs) := by
  constructor
  · rintro ⟨tape, format, success⟩
    obtain ⟨exec, bounds, placement⟩ := (trace.replacement_iff ok large format state).mp success
    exact ⟨exec, bounds, placement.fits⟩
  · rintro ⟨exec, bounds, fits⟩
    obtain ⟨choices, _, _, valid, len, pad⟩ := packed_six_bit_tape fits
    have format : TapeFits result.output.size (packChoices choices) := ⟨len,pad⟩
    exact ⟨_, format, (trace.replacement_iff ok large format state).mpr ⟨exec,bounds,valid⟩⟩

end RegScript.ExecutionReads
