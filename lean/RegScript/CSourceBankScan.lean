import RegScript.CSourceReleaseReaders
import RegScript.CSource.Header.Bank
import RegScript.ReleaseControl

namespace RegScript.CSource.BankScan
open ReleaseControl

private structure Rules where
  explicitId : Nat
  shift : Nat
  indexed : Nat
  escape : Nat

private def Rules.lines (f : Rules) : List String := [
  "static _Bool scan_deque_op(Reader *r, unsigned int kind) {",
  s!"    if (kind >= {f.explicitId} && !rs_take(r, 1, ((void *)0)))",
  "        return 0;",
  s!"    if ((kind >> {f.shift}) != {f.indexed} && kind != {f.explicitId} && kind != 166)",
  "        return 1;",
  "    uint8_t age;",
  "    uint32_t distance;",
  s!"    return rs_byte(r, &age) && (age != {f.escape} || rs_uleb32(r, &distance));",
  "}"]

private def imported : {f : Rules // cFunctionLines! "scan_deque_op" = f.lines} :=
  ⟨⟨160,4,4,255⟩, by decide +kernel⟩

/-- Project the residual span returned by the source ULEB reader back into
the byte representation used by the bounded cursor. -/
def distance (wire : Bytes) : Option (Nat × Bytes) :=
  (Header.nativeU32 (wire.map UInt8.toFin)).map fun (n,r) => (n,r.map UInt8.ofFin)

theorem distance_eq (wire : Bytes) : distance wire = ReleaseBatch.u32 wire := by
  rw [distance, ← ReleaseBatch.u32_native]
  cases rd : ReleaseBatch.u32 wire with
  | none => rfl
  | some pair =>
    obtain ⟨n,bytes⟩ := pair
    change some (n,(bytes.map UInt8.toFin).map UInt8.ofFin) = some (n,bytes)
    clear rd
    congr 2
    induction bytes with
    | nil => rfl
    | cons b tail ih => simp only [List.map_cons, ih]; rfl

private def index (kind : Nat) (wire : Bytes) : Option (Nat × Bytes) := do
  if kind < imported.val.explicitId then return (kind%16,wire)
  let ([id], rest) ← ReleaseReaders.payload 1 wire | none
  return (id.toNat,rest)

/-- Structural scanning only tests the existence of the explicit bank byte.
Read its immutable contents when annotating the successfully framed atom. -/
private def after (dst kind id : Nat) (tail : Bytes) : Option Frame := do
  if (kind >>> imported.val.shift) != imported.val.indexed && kind != imported.val.explicitId && kind != 166 then
    return .special (.bank dst kind id none) tail
  let (age, rest) ← ReleaseReaders.byte tail
  if age.toNat != imported.val.escape then return .special (.bank dst kind id (some (age,0))) rest
  let (n, rest) ← distance rest
  return .special (.bank dst kind id (some (age,n))) rest

def operands (dst kind : Nat) (wire : Bytes) : Option Frame := do
  guard (!HeaderBank.plan.rejects dst (cEnumValue! "RS_REGISTERS"))
  let (id, tail) ← index kind wire
  after dst kind id tail

private theorem index_eq (kind : Nat) (wire : Bytes) :
    index kind wire = if kind ≥ 0xa0 then
      match wire with | [] => none | b::bs => some (b.toNat,bs)
      else some (kind%16,wire) := by
  by_cases ext : kind ≥ 160
  · have low : ¬kind < 160 := by omega
    cases wire <;> simp [index, imported, ReleaseReaders.payload_eq, Wire.span, ext, low]
  · have low : kind < 160 := by omega
    cases wire <;> simp [index, imported, ext, low]

theorem operands_eq (dst kind : Nat) (wire : Bytes) (nibble : dst < 16) :
    operands dst kind wire = bankFrame dst kind wire := by
  let spec (id : Nat) (bs : Bytes) : Option Frame := do
    if kind / 16 = 4 || (kind = 0xa0 || kind = 166) then
      let age :: tail := bs | none
      if age = 0xff then
        let (n, rest) ← ReleaseBatch.u32 tail
        return .special (.bank dst kind id (some (age,n))) rest
      return .special (.bank dst kind id (some (age,0))) tail
    return .special (.bank dst kind id none) bs
  have eq (id : Nat) (bs : Bytes) : after dst kind id bs = spec id bs := by
    by_cases form : kind / 16 = 4 || (kind = 0xa0 || kind = 166)
    · have disj : kind/16 = 4 ∨ kind = 160 ∨ kind = 166 := by simpa using form
      have neg : ¬((kind/16 ≠ 4 ∧ kind ≠ 160) ∧ kind ≠ 166) := by omega
      cases bs with
      | nil => simp [after, spec, form, imported, ReleaseReaders.byte_eq, Nat.shiftRight_eq_div_pow, neg]
      | cons age tail =>
        by_cases esc : age = 255
        · subst age; simp [after,spec,form,imported,ReleaseReaders.byte_eq,Nat.shiftRight_eq_div_pow,neg,distance_eq]
        · have byte : age.toNat ≠ 255 := fun he => esc (UInt8.toNat_inj.mp he)
          simp [after,spec,form,imported,ReleaseReaders.byte_eq,Nat.shiftRight_eq_div_pow,neg,esc,byte]
    · have fail : (kind/16 ≠ 4 ∧ kind ≠ 160) ∧ kind ≠ 166 := by simpa [and_assoc] using form
      simp [after,spec,imported, Nat.shiftRight_eq_div_pow, fail]
  have allowed : (!HeaderBank.plan.rejects dst (cEnumValue! "RS_REGISTERS")) = true ↔ dst < 15 :=
    HeaderBank.allowed (Nat.le_of_lt_succ nibble)
  by_cases reg : dst < 15
  · by_cases ext : kind ≥ 160
    · cases wire with
      | nil => simp [operands,bankFrame,index_eq,ext,reg,guard,allowed]
      | cons id bs => cases bs <;> simpa [operands,bankFrame,index_eq,ext,reg,guard,spec,allowed] using eq id.toNat _
    · cases wire <;> simpa [operands,bankFrame,index_eq,ext,reg,guard,spec,allowed] using eq (kind%16) _
  · simp [operands,bankFrame,reg,guard,failure,allowed]

end RegScript.CSource.BankScan
