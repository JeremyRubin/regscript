import RegScript.RV.Load.Input
import RegScript.RV.Load.Fields
import RegScript.RV.Load.Writes
import RegScript.RV.Emit.Source

namespace RegScript.RVReadLiterals
open RV64 RestrictedC Zstd Zstd.LiteralSource RVEmitLiterals
open RVCopyLiterals (PlainAt)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private theorem success {r : Registers} {m : RAM} {f src sp out base cap : Nat}
    {input : ByteArray} {width kind : Nat} (header : Nat)
    (layout : Layout r f src input.size)
    (data : ∀ i < input.size, input[i]? = some (m (src+i)))
    (stable : StableSpan sp out src input.size)
    (buffer : src+input.size ≤ base ∨ base+cap ≤ src)
    (record : src+input.size ≤ r 13 ∨ r 13+92 ≤ src)
    (raw : kind ≤ 1) (span : width ≤ 3) :
    let count := flatCount m src width
    let n := if kind = 0 then count else 1
    let after := flatMemory r m f src input.size kind width count
    let source : Source := if kind = 0 then .plain input width else .repeated (input[width]?.getD 0)
    let rest := input.extract (width+n) input.size
    count ≤ r 12 → width+n ≤ input.size →
      Loaded after sp out (r 13) base cap header count [⟨source, count⟩] ∧
      readLE after 8 (r 11+8) = rest.size ∧
      PlainAt after (readLE after 8 (r 11)) rest 0 rest.size := by
  intro count n after source rest limit fits
  have small : count < 256^4 := by
    have low := read_fits m width src
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
      (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨ptr, mode, size, cursor, left, same⟩ :=
    flat_fields (m := m) layout raw small limit fits
  refine ⟨?_, ?_, ?_⟩
  · unfold source
    have endPtr := layout.endPtr
    unfold StableSpan at stable
    have flat : Flat after
        sp out (r 13) base cap (src+width) n count kind :=
      ⟨ptr, mode, size, ⟨by omega, by omega⟩, by omega, by omega⟩
    have bytes (i : Nat) (hi : i < n) :
        input[width+i]? = some (flatMemory r m f src input.size kind width count (src+width+i)) := by
      rw [Nat.add_assoc, same _ (by omega), data _ (by omega)]
    by_cases plain : kind = 0
    · rw [if_pos plain]
      have len : n = count := if_pos plain
      rw [len, plain] at flat
      exact .plain flat (by omega) ⟨by omega, fun i hi => bytes i (by omega)⟩
    · rw [if_neg plain]
      have len : n = 1 := if_neg plain
      rw [len, show kind = 1 by omega] at flat
      exact .repeated flat (by
        have b := bytes 0 (by omega)
        simp only [Nat.add_zero] at b
        rw [b]
        rfl)
  · unfold after rest
    rw [left, ByteArray.size_extract, Nat.min_self]
  · unfold after rest
    rw [cursor, ByteArray.size_extract, Nat.min_self]
    exact suffix (fun i hi => (data i hi).trans (congrArg some (same i hi).symm)) fits

private theorem short_load (input : ByteArray) (limit : Nat) (prior : Option Huffman)
    (raw : byteAt input 0 % 4 ≤ 1)
    (short : ¬zstdLiteralProgram.rawBytes (byteAt input 0 / 4 % 4) ≤ input.size) :
    load input limit prior = none := by
  unfold LiteralSource.load
  by_cases empty : input.size = 0
  · simp [le, guard, empty, failure]
  have head : le input 0 1 = some (byteAt input 0) := by
    simp [le, guard, little, show 1 ≤ input.size by omega]
  rw [head]
  simp only [bind, Option.bind_some]
  have mode : byteAt input 0 &&& zstdLiteralProgram.kindMask = byteAt input 0 % 4 :=
    Nat.and_two_pow_sub_one_eq_mod _ 2
  have fmt : (byteAt input 0 >>> zstdLiteralProgram.kindBits) &&& zstdLiteralProgram.formatMask =
      byteAt input 0 / 4 % 4 := by
    change (byteAt input 0 >>> 2) &&& (2^2-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rw [mode, fmt, if_pos (show byteAt input 0 % 4 ≤ zstdLiteralProgram.repeated from raw)]
  simp [guard, short, failure]

/-- On flat sections the linked loader agrees with the reference decision,
including empty and truncated input. Success supplies the emitter's RAM invariant and a reader
for the parser's exact unread suffix, with the prior tree unchanged. -/
theorem drive_flat_load {r : Registers} {m : RAM} {f src sp out base cap : Nat}
    (k header : Nat) (input : ByteArray) (prior : Option Huffman)
    (layout : Layout r f src input.size)
    (length : readLE m 8 (r 11+8) = input.size) (pointer : readLE m 8 (r 11) = src)
    (data : ∀ i < input.size, input[i]? = some (m (src+i)))
    (stable : StableSpan sp out src input.size)
    (buffer : src+input.size ≤ base ∨ base+cap ≤ src)
    (record : src+input.size ≤ r 13 ∨ r 13+92 ≤ src)
    (raw : byteAt input 0 % 4 ≤ 1) :
    let run := (linked readLiteralsBytes (k+71) r).drive m
    match load input (r 12) prior with
    | none => Returned r 0 run.1
    | some (ss, tree, rest) =>
      Returned r 1 run.1 ∧ tree = prior ∧ LoaderWrites r f m run.2 ∧ remaining ss ≤ r 12 ∧
      Loaded run.2 sp out (r 13) base cap header (remaining ss) ss ∧
      readLE run.2 8 (r 11+8) = rest.size ∧
      PlainAt run.2 (readLE run.2 8 (r 11)) rest 0 rest.size := by
  intro run
  by_cases enough : zstdLiteralProgram.rawBytes (byteAt input 0 / 4 % 4) ≤ input.size
  case neg =>
    unfold run
    generalize eq : (linked readLiteralsBytes (k+71) r).drive m = result
    have rejected := short_load input (r 12) prior raw enough
    by_cases empty : input.size = 0
    · rewrite [rejected]
      have failed := reaches_drive (mem := m) (call_empty (k+67) layout.ret layout.record)
        ⟨length.trans empty, trivial⟩
      rw [show k+67+4 = k+71 by omega, eq] at failed
      exact failed.1
    have first : byteAt input 0 = (m src).toNat := by
      simp only [byteAt, data 0 (by omega), Nat.add_zero, Option.getD_some]
    rw [first] at raw enough
    have backed := layout.backed
    have space := layout.lit
    have apart := layout.apart
    have reject := drive_short (k+28) layout.room layout.stack layout.record (by omega)
      length (by omega) pointer layout.stable (by omega) (by omega) layout.ret layout.fits
    dsimp only at reject
    rw [if_neg (Nat.not_lt.mpr raw), show k+28+43 = k+71 by omega, eq] at reject
    rewrite [rejected]
    exact (reject (Nat.lt_of_not_ge enough)).1
  have bounds := flat_bounds (byteAt input 0)
  have first : byteAt input 0 = (m src).toNat := by
    simp only [byteAt, data 0 (by omega), Nat.add_zero, Option.getD_some]
  rw [load_flat input (r 12) prior raw bounds enough, first,
    little_read data 0 _ (by rw [Nat.zero_add, ← first]; exact enough), Nat.add_zero src]
  rw [first] at raw enough bounds
  let kind := (m src).toNat%4
  let width := zstdLiteralProgram.rawBytes ((m src).toNat/4%4)
  let count := flatCount m src width
  let n := if kind = 0 then count else 1
  rw [show readLE m width src / (if width = 1 then 8 else 16) = count from rfl]
  have proof := drive_flat k layout length pointer raw enough
  unfold run
  generalize (linked readLiteralsBytes (k+71) r).drive m = execution at proof ⊢
  obtain ⟨returned, memory⟩ := proof
  by_cases ok : count ≤ r 12 ∧ n ≤ input.size-width
  · rw [if_pos ok]
    rw [if_pos ok] at returned
    have fits : width+n ≤ input.size := by omega
    rw [memory]
    refine ⟨returned, rfl, flat_writes kind width count, ok.1, ?_⟩
    exact success (width := width) (kind := kind) header layout data stable buffer record
      raw bounds.2 ok.1 fits
  · rw [if_neg ok]
    rw [if_neg ok] at returned
    exact returned

end RegScript.RVReadLiterals
