import RegScript.CSource.Value.Field
import RegScript.Verifier.Source.Value
import RegScript.CSource.Clang.Verifier

namespace RegScript.CSource.ValueSlice
open RestrictedC.Verifier

set_option maxRecDepth 16384

/-- The debit precedes the program and register cases and uses the
decoded output width in both. -/
private def readCharge (p : Program) : Option Nat := do
  let .block (_ :: _ :: _ :: _ :: _ ::
      .branch (.unary "!" "int" (.call "_Bool" (.convert .function _ (.fn "debit" _))
        [.load (.param "m" "Machine *"),
         .call "size_t" (.convert .function _ (.fn "units" _))
           [.convert .integral "size_t" (.load (.dot "width" "uint32_t" (.var "spec" "RsSlice"))),
            .convert .integral "size_t" (.num n "int")]])) _ .absent :: _) := p.body | none
  return n

def chargeWidth := ((Clang.read Value.importedPackedSlice).bind readCharge).get (by rfl)

theorem charge : chargeWidth = 8 := by rfl

end RegScript.CSource.ValueSlice

namespace RegScript.CSource.BaseValue
open VM

def emit (data : Bytes) (offset bits : Nat) : Nat → Bytes
  | 0 => []
  | k+1 =>
    let n := if bits % 8 = 0 then 8 else bits % 8
    fieldAt data offset n.toUInt8 :: emit data (offset+n) (bits-n) k

private theorem emit_len (data : Bytes) (off bits k : Nat) : (emit data off bits k).length = k := by
  induction k generalizing off bits <;> simp [emit, *]

private theorem emit_byte (data : Bytes) (off bits k i : Nat) (len : k = units bits)
    (hi : i < k) (fits : off + bits ≤ 8 * data.length) :
    (emit data off bits k)[i]'(by simpa [emit_len] using hi) =
      let sh := 8 * (k - 1 - i)
      let n := min 8 (bits - sh)
      UInt8.ofNat (field (unsigned data) (8*data.length) (off + bits - sh - n) n) := by
  induction k generalizing off bits i with
  | zero => omega
  | succ k ih =>
    simp only [units] at len
    let n := if bits % 8 = 0 then 8 else bits % 8
    have decomposition : bits = n + 8*k := by dsimp [n]; split <;> omega
    have nonzero : 0 < n := by dsimp [n]; split <;> omega
    have bound : n ≤ 8 := by dsimp [n]; split <;> omega
    have nat : n.toUInt8.toNat = n := Nat.mod_eq_of_lt (by omega)
    simp only [emit]
    cases i with
    | zero =>
      change fieldAt data off n.toUInt8 = _
      rw [fieldAt_eq _ _ _ (by omega) (by omega) (by omega), nat]
      simp only [Nat.sub_zero, Nat.add_sub_cancel]
      rw [show bits - 8*k = n by omega, Nat.min_eq_right bound]
      congr 2; omega
    | succ i =>
      have nextLen : k = units (bits - n) := by unfold units; omega
      have rest := ih (off+n) (bits-n) i nextLen (by omega) (by omega)
      change (emit data (off+n) (bits-n) k)[i]'(by rw [emit_len]; omega) = _
      rw [rest]
      dsimp only
      have width : 8 * (k - 1 - i) + 8 ≤ bits-n := by omega
      have one : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
      rw [one, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      congr 2; omega

def bitOutput (data : Bytes) (off bits width : Nat) :=
  List.replicate (width - units bits) (0 : UInt8) ++ emit data off bits (units bits)

theorem bitOutput_eq (data : Bytes) (off bits width : Nat) (fits : off + bits ≤ 8 * data.length)
    (room : bits ≤ 8 * width) :
    bitOutput data off bits width =
      bigEndian (field (unsigned data) (8*data.length) off bits) width := by
  have cap : units bits ≤ width := by unfold units; omega
  apply List.ext_getElem
  · simp [bitOutput, emit_len]; omega
  · intro i _ hr
    have hi : i < width := by simpa using hr
    rw [slice_byte _ _ _ _ _ _ hi fits]
    dsimp only
    by_cases pad : i < width - units bits
    · have padded : bits ≤ 8*(width-1-i) := by unfold units at pad; omega
      simp [bitOutput, pad, padded]
    · have used : ¬ bits ≤ 8*(width-1-i) := by unfold units at pad; omega
      simp only [bitOutput, List.getElem_append, List.length_replicate, pad, ↓reduceDIte, used, ↓reduceIte]
      rw [emit_byte _ _ _ _ _ rfl (by omega) fits]
      dsimp only
      rw [show units bits - 1 - (i - (width - units bits)) = width - 1 - i by omega]

def byteOutput (data : Bytes) (start size width : Nat) :=
  List.replicate (width-size) (0 : UInt8) ++ (data.drop start).take size

theorem byteOutput_eq (data : Bytes) (start size width : Nat) (fits : start + size ≤ data.length)
    (room : size ≤ width) :
    byteOutput data start size width =
      bigEndian (field (unsigned data) (8*data.length) (8*start) (8*size)) width := by
  apply List.ext_getElem
  · simp [byteOutput, Nat.min_eq_left (show size ≤ data.length - start by omega)]; omega
  · intro i _ hr
    have hi : i < width := by simpa using hr
    rw [slice_byte_mode _ _ _ _ _ _ hi room (by omega)]
    by_cases pad : i < width - size
    · simp [byteOutput, pad]
    · simp only [byteOutput, List.getElem_append, List.length_replicate, pad, ↓reduceDIte,
        ↓reduceIte, List.getElem_take, List.getElem_drop]
      let pos := start + (i - (width-size))
      have hp : pos < data.length := by dsimp [pos]; omega
      have decomp : data.take pos ++ [data[pos]] ++ data.drop (pos+1) = data := by
        rw [List.take_append_getElem hp, List.take_append_drop]
      have aligned := slice_aligned_byte (data.take pos) (data.drop (pos+1)) data[pos]
      rw [decomp, List.length_take, Nat.min_eq_left (Nat.le_of_lt hp)] at aligned
      exact aligned.symm

end RegScript.CSource.BaseValue
