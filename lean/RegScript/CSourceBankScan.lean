import RegScript.CSource.Memory.Fields
import RegScript.CSource.Header.Bank
import RegScript.CSource.Header.BankRead
import RegScript.ReleaseControl

namespace RegScript.CSource.BankScan
open ReleaseControl
open HeaderBankRead (rules fields)

/-- Structural scanning only tests the existence of the explicit bank byte.
Use its immutable contents when annotating the successfully framed atom. -/
private def index (kind : Nat) (mem : Bytes) (r : Reader) : Option (Nat × Reader) := do
  if kind < rules.explicitId then return (kind%16,r)
  let next ← Reader.take? 1 r
  let id ← (r.unread mem).head?
  return (id.toNat,next)

private def after (dst kind id : Nat) (mem : Bytes) (r : Reader) : Option Frame := do
  if (kind >>> rules.shift) != rules.indexed && kind != rules.first && kind != rules.second then
    return .special (.bank dst kind id none) (r.unread mem)
  let (age,next) ← Reader.byte? mem r
  if age.toNat != rules.escape then
    return .special (.bank dst kind id (some (age,0))) (next.unread mem)
  let (n,rest) ← Reader.word? mem next
  return .special (.bank dst kind id (some (age,n))) (rest.unread mem)

def operands (dst kind : Nat) (mem : Bytes) (r : Reader) : Option Frame := do
  guard (!HeaderBank.plan.rejects dst (cEnumValue! "RS_REGISTERS"))
  let (id,tail) ← index kind mem r
  after dst kind id mem tail

private theorem index_bind {mem : Bytes} {r : Reader} {max : Nat} (live : r.Live mem max)
    (kind : Nat) {f : Nat × Reader → Option α} {g : Nat × Bytes → Option α}
    (step : ∀ id next, Reader.Live next mem max → f (id,next) = g (id,next.unread mem)) :
    (index kind mem r >>= f) = ((if kind ≥ 0xa0 then
      match r.unread mem with | [] => none | b::bs => some (b.toNat,bs)
      else some (kind%16,r.unread mem)) >>= g) := by
  by_cases ext : kind ≥ 160
  · have low : ¬kind < 160 := by omega
    simp only [index,fields,low,ext,↓reduceIte]
    have hit := Reader.take_spec 1 live
    generalize Reader.take? 1 r = result at hit ⊢
    cases xs : r.unread mem with
    | nil => rw [xs] at hit; cases hit; rfl
    | cons b tail =>
      rw [xs] at hit
      cases hit with
      | @some next _ pair =>
        have suffix := step b.toNat next pair.1
        rw [pair.2] at suffix
        exact suffix
  · have low : kind < 160 := by omega
    simp only [index,fields,low,ext,↓reduceIte]
    exact step (kind%16) r live

private def spec (dst kind id : Nat) (bs : Bytes) : Option Frame := do
  if kind / 16 = 4 || (kind = 0xa0 || kind = 166) then
    let age :: tail := bs | none
    if age = 0xff then
      let (n,rest) ← ReleaseBatch.u32 tail
      return .special (.bank dst kind id (some (age,n))) rest
    return .special (.bank dst kind id (some (age,0))) tail
  return .special (.bank dst kind id none) bs

private theorem after_eq {mem : Bytes} {r : Reader} {max : Nat} (live : r.Live mem max)
    (dst kind id : Nat) : after dst kind id mem r = spec dst kind id (r.unread mem) := by
  by_cases form : kind / 16 = 4 || (kind = 0xa0 || kind = 166)
  · have disj : kind/16 = 4 ∨ kind = 160 ∨ kind = 166 := by simpa using form
    have neg : ¬((kind/16 ≠ 4 ∧ kind ≠ 160) ∧ kind ≠ 166) := by omega
    simp [after,fields,Nat.shiftRight_eq_div_pow,neg]
    refine (Reader.byte_bind live (g := fun p => spec dst kind id (p.1::p.2)) ?_).trans
      (by cases r.unread mem <;> simp [spec,form])
    intro age next valid
    by_cases esc : age = 255
    · subst age
      simp only [spec,form,↓reduceIte]
      apply Reader.u32_bind valid
      intros
      rfl
    · have byte : age.toNat ≠ 255 := fun he => esc (UInt8.toNat_inj.mp he)
      simp [spec,form,byte,esc]
  · have fail : (kind/16 ≠ 4 ∧ kind ≠ 160) ∧ kind ≠ 166 := by simpa [and_assoc] using form
    simp [after,spec,fields,Nat.shiftRight_eq_div_pow,fail]

theorem operands_eq {mem : Bytes} {r : Reader} {max : Nat} (live : r.Live mem max)
    (dst kind : Nat) (nibble : dst < 16) :
    operands dst kind mem r = bankFrame dst kind (r.unread mem) := by
  have allowed : (!HeaderBank.plan.rejects dst (cEnumValue! "RS_REGISTERS")) = true ↔ dst < 15 :=
    HeaderBank.allowed (Nat.le_of_lt_succ nibble)
  by_cases reg : dst < 15
  · simp only [operands,bankFrame,guard,allowed,reg,↓reduceIte,pure,bind,Option.bind_some]
    refine (index_bind live kind (g := fun p => spec dst kind p.1 p.2) ?_).trans ?_
    · intro id next valid
      exact after_eq valid dst kind id
    · split <;> cases r.unread mem <;> rfl
  · simp [operands,bankFrame,reg,guard,failure,allowed]

end RegScript.CSource.BankScan
