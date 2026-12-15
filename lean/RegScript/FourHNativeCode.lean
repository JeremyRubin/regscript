import RegScript.FourHBuildQuick
import RegScript.FourHCodeSource
import RegScript.FourHPacked

namespace RegScript.FourHNative
open FourHWire (Code Read)
open FourHCanonical (fits occupied)
open FourHQuickPrefix (Entry)

structure NativeCode where
  flat : FlatCode
  quick : Nat → Option Entry

def NativeCode.represents (native : NativeCode) (wire : Code) : Prop :=
  native.flat.represents wire ∧ 0 < wire.size ∧ wire.size ≤ 16 ∧
  native.flat.count 0 = 0 ∧ QuickSound native.flat 15 native.quick

def NativeCode.read (code : NativeCode) : Read Nat := code.flat.fast compiledFormat.maxWidth code.quick

/-- The native reader uses nine lookahead bits and falls through to the
fixed fifteen-width loop. The wire reader uses just its actual row count. -/
theorem NativeCode.read_eq {code : NativeCode} {wire : Code} (rep : code.represents wire) :
    code.read = FourHWire.symbol wire := by
  obtain ⟨rows,positive,limit,zero,quick⟩ := rep
  change code.flat.fast 15 code.quick = _
  rw [fast_eq _ _ _ zero quick]
  have tail (j : Nat) (h : 1+(wire.size-1) ≤ j) : code.flat.count j = 0 := by
    rw [rows.1]; simp [show ¬j < wire.size by omega]
  have shorter := walk_extra code.flat 1 0 0 0 (wire.size-1) (16-wire.size) tail (by decide)
  rw [show wire.size-1+(16-wire.size) = 15 by omega] at shorter
  exact shorter.trans (flat_symbol_eq _ _ rows positive zero)

def buildCode (widths : Array Nat) (limit : Nat) : Option NativeCode := do
  let f ← packWidths widths limit
  let pairs ← codeLayout (sizesAt f.count 1 compiledFormat.maxWidth)
  return ⟨f, fillQuick f pairs⟩

theorem buildCode_eq (widths : Array Nat) (limit : Nat) (limitOk : limit = 7 ∨ limit = 15)
    (_size : widths.size ≤ 400) (_bounded : ∀ x ∈ widths, x ≤ limit) :
    Option.Rel NativeCode.represents (buildCode widths limit) (FourHWire.codeTable widths limit) := by
  cases h : FourHWire.byWidth widths limit with
  | none => simp [buildCode, packWidths_reject h, FourHWire.codeTable, h]
  | some wire =>
    obtain ⟨f,pf,rows⟩ := packWidths_represents h
    have ⟨size,zero⟩ := byWidth_shape h
    have capacity : limit ≤ 15 := by omega
    have countEq : f.count = rowCounts wire := funext rows.1
    have check := layout_fits_wire wire limit size capacity
    let ns := sizesAt f.count 1 15
    have check' : fits 0 2 ns ↔ FourHWire.kraftSlots wire limit = 2^limit := by simpa [ns,countEq] using check
    cases built : codeLayout ns with
    | none =>
      have bad : ¬FourHWire.kraftSlots wire limit = 2^limit := by
        intro complete
        have hh := (codeLayout_eq ns (firstCodes 0 0 ns)).mpr
          ⟨(FourHCanonical.complete_iff _).mp (check'.mpr complete),rfl⟩
        rw [built] at hh; contradiction
      have fail : codeLayout (sizesAt f.count 1 15) = none := built
      simp [buildCode, compiledFormat, pf, fail, FourHWire.codeTable, h, bad]
    | some pairs =>
      obtain ⟨full,rfl⟩ := (codeLayout_eq ns pairs).mp built
      have exactFit := (FourHCanonical.complete_iff ns).mpr full
      have complete := check'.mp exactFit
      have good : codeLayout (sizesAt f.count 1 15) = some (firstCodes 0 0 ns) := built
      simp [buildCode, compiledFormat, pf, good, FourHWire.codeTable, h, complete]
      have empty : f.count 0 = 0 := by rw [countEq, zero]
      exact ⟨rows, by omega, by omega, empty, fillQuick_sound f empty exactFit⟩

end RegScript.FourHNative
