import RegScript.CSource.Value.DigitProgram
import RegScript.ReleaseFieldOps

namespace RegScript.CSource.DigitProgram
open RestrictedC.Verifier

set_option maxRecDepth 16384

/-- The field address is computed in unsigned int before the
conversion to size_t. No index is available in the initializer. -/
private def word (a : Args) (index : Option UInt32) : Expr → Option UInt32
  | .convert .integral "unsigned int" (.num n "int") => do
    guard (n < 2^31)
    return n.toUInt32
  | .convert .integral "unsigned int" (.load (.var x "uint8_t")) => do
    return (← a.byte x).toUInt32
  | .load (.var "i" "unsigned int") => index
  | .op "+" "unsigned int" l r => do return (← word a index l) + (← word a index r)
  | .op "*" "unsigned int" l r => do return (← word a index l) * (← word a index r)
  | _ => none

private def test (a : Args) (e : Expr) (i : UInt32) : Option Bool := do
  let .op "<" "int" l r := e | none
  return (← word a (some i) l) < (← word a (some i) r)

private def advance : Expr → UInt32 → Option UInt32
  | .unary "++" "unsigned int" (.var "i" "unsigned int"), i => some (i+1)
  | _, _ => none

/-- Only a field crossing a byte boundary may read the next byte.
Treat an invalid load or store as stuck execution. -/
private def store (v buf : Bytes) (slot bit width : UInt32) : Option Bytes := do
  let idx := bit.toNat / ValueField.rules.divisor
  let avail := ValueField.rules.available - bit.toNat % ValueField.rules.modulus
  guard (1 ≤ width.toNat ∧ width.toNat ≤ 8 ∧ idx < v.length ∧
    (avail < width.toNat → idx + ValueField.rules.next < v.length))
  let digit := BaseValue.fieldAt v bit.toNat width.toUInt8
  guard (slot.toNat < buf.length)
  return buf.set slot.toNat digit

private def assign (v : Bytes) (a : Args) (s : Stmt) (i : UInt32) (buf : Bytes) : Option Bytes := do
  let .eval (.op "=" "uint8_t"
    (.index "uint8_t" (.convert .array "uint8_t *" (.var "result" "uint8_t[64]")) dst)
    (.call "uint8_t" (.convert .function "uint8_t (*)(RsSpan, size_t, unsigned int)"
      (.fn "field" "uint8_t (RsSpan, size_t, unsigned int)"))
      [.load (.var "value" "RsSpan"),.convert .integral "size_t" bit,width])) := s | none
  store v buf (← word a (some i) dst) (← word a (some i) bit) (← word a (some i) width)

private def loop (more : UInt32 → Option Bool) (step : UInt32 → Bytes → Option Bytes)
    (inc : UInt32 → Option UInt32) (i : UInt32) (buf : Bytes) (fuel : Nat) : Option Bytes := do
  if !(← more i) then return buf
  match fuel with
  | 0 => none
  | n+1 =>
    let written ← step i buf
    loop more step inc (← inc i) written n

def fill (v : Bytes) (a : Args) (buf : Bytes) : Option Bytes := do
  let .forLoop (.declare [⟨"i","unsigned int",some init,none,false⟩]) cond inc step :=
    body.fill | none
  loop (test a cond) (assign v a step) (advance inc) (← word a none init) buf a.count.toNat

private def position (a : Args) (i : UInt32) :=
  a.offset.toUInt32 + i * a.width.toUInt32

private theorem store_eq {v buf : Bytes} {a : Args} (ok : a.fits v.length)
    (size : buf.length = 64) {i : UInt32} (visit : i.toNat < a.count.toNat) :
    store v buf i (position a i) a.width.toUInt32 =
      some (buf.set i.toNat (BaseValue.fieldAt v (a.offset.toNat + i.toNat*a.width.toNat) a.width)) := by
  obtain ⟨one,eight,_⟩ := (ValueDigits.fits_iff ..).mp ok
  obtain ⟨slot,bound,room⟩ := ValueDigits.access ok a.offset.toNat_lt visit
  have product : i.toNat * a.width.toNat < 2^32 := by omega
  have exactBit : (position a i).toNat = a.offset.toNat + i.toNat*a.width.toNat := by
    rw [position,UInt32.toNat_add,UInt32.toNat_mul,UInt8.toNat_toUInt32,UInt8.toNat_toUInt32,
      Nat.mod_eq_of_lt product,Nat.mod_eq_of_lt bound]
  obtain ⟨first,_,_,extra⟩ := ValueField.accesses one eight room
  unfold store
  rw [exactBit]
  dsimp only
  unfold guard
  rw [UInt8.toNat_toUInt32,if_pos (by exact ⟨one,eight,first,fun h => (extra h).1⟩),
    if_pos (by omega)]
  simp

private def run (v : Bytes) (a : Args) :=
  loop (fun i => some (decide (i < a.count.toUInt32)))
    (fun i buf => store v buf i (position a i) a.width.toUInt32) (fun i => some (i+1))

private theorem run_eq {v : Bytes} {a : Args} (ok : a.fits v.length)
    (fuel : Nat) (i : UInt32) (buf : Bytes) (size : buf.length = 64)
    (filled : buf.take i.toNat = ReleaseFieldOps.digits v a.offset.toNat a.width i.toNat)
    (remaining : i.toNat + fuel = a.count.toNat) :
    run v a i buf fuel =
      some (ReleaseFieldOps.digits v a.offset.toNat a.width a.count.toNat ++ buf.drop a.count.toNat) := by
  induction fuel generalizing i buf with
  | zero =>
    have last : i.toNat = a.count.toNat := by omega
    rw [last] at filled
    rw [run,loop]
    simp only [UInt32.lt_iff_toNat_lt,UInt8.toNat_toUInt32,last,Nat.lt_irrefl,decide_false,
      bind,pure,Option.bind_some,Bool.not_false,↓reduceIte]
    rw [← filled,List.take_append_drop]
  | succ fuel ih =>
    have visit : i.toNat < a.count.toNat := by omega
    have next : (i+1).toNat = i.toNat+1 := by
      have := a.count.toNat_lt
      rw [UInt32.toNat_add,UInt32.toNat_one,Nat.mod_eq_of_lt (by omega)]
    let digit := BaseValue.fieldAt v (a.offset.toNat + i.toNat*a.width.toNat) a.width
    let out := buf.set i.toNat digit
    have length : out.length = 64 := List.length_set.trans size
    have inside : i.toNat < out.length := by
      rw [length]
      exact (ValueDigits.access ok a.offset.toNat_lt visit).1
    have written : out.take (i+1).toNat =
        ReleaseFieldOps.digits v a.offset.toNat a.width (i+1).toNat := by
      rw [next,List.take_succ_eq_append_getElem inside]
      unfold out
      rw [List.take_set_of_le (Nat.le_refl _),List.getElem_set_self,filled]
      simp [ReleaseFieldOps.digits,List.range_succ,digit]
    have rest := ih (i+1) out length written (by omega)
    unfold out at rest
    rw [List.drop_set_of_lt visit] at rest
    rw [run,loop]
    simp only [UInt32.lt_iff_toNat_lt,UInt8.toNat_toUInt32,visit,decide_true,
      bind,Option.bind_some,Bool.not_true,Bool.false_eq_true,↓reduceIte,store_eq ok size visit]
    exact rest

/-- Each successful visit initializes one new result byte. The test
must terminate the loop even after the last available iteration. -/
theorem fill_eq {v : Bytes} {a : Args} (ok : a.fits v.length)
    (buf : Bytes) (size : buf.length = 64) :
    fill v a buf =
      some (ReleaseFieldOps.digits v a.offset.toNat a.width a.count.toNat ++ buf.drop a.count.toNat) := by
  change run v a 0 buf a.count.toNat = _
  exact run_eq ok _ 0 buf size rfl (Nat.zero_add _)

def output (abi : Charge.SizeABI) (v : Bytes) (a : Args) (buf : Bytes) : Option Bytes := do
  let written ← fill v a buf
  let n ← number abi a v.length body.length
  guard (n ≤ written.length)
  return written.take n

/-- The span passed to rs_write_value contains exactly the initialized
prefix, independently of the original contents of the local array. -/
theorem output_eq (abi : Charge.SizeABI) {v : Bytes} {a : Args} (ok : a.fits v.length)
    (buf : Bytes) (size : buf.length = 64) :
    output abi v a buf = some (ReleaseFieldOps.digits v a.offset.toNat a.width a.count.toNat) := by
  have span : number abi a v.length body.length = some a.count.toNat :=
    congrArg some (size_byte abi a.count)
  have length : (ReleaseFieldOps.digits v a.offset.toNat a.width a.count.toNat).length =
      a.count.toNat := by simp [ReleaseFieldOps.digits]
  simp [output,fill_eq ok buf size,span,guard,List.take_left' length,length]

end RegScript.CSource.DigitProgram
