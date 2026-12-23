import RegScript.CSource.Memory.Fields
import RegScript.CSource.Header.BankRead
import RegScript.ReleaseControl

namespace RegScript.CSource.BankScan
open ReleaseControl
open HeaderBankRead (Rules rules fields)

/-- A cursor operand must match the entire encoded bank ID. -/
private def index (plan : Rules) (kind : Nat) (mem : Bytes) (r : Reader) : Option (Nat × Reader) := do
  if !plan.explicitId kind then return (kind%16,r)
  let (id,next) ← Reader.byte? mem r
  return (id.toNat,next)

private def after (plan : Rules) (bindings : Bytes) (dst kind id : Nat) (mem : Bytes) (r : Reader) : Option Frame := do
  if plan.immediate kind then
    return .special (.bank dst kind id none) (r.unread mem)
  let (age,next) ← Reader.byte? mem r
  if plan.upperByte age then
    let rest ← Reader.take? 1 next
    let upper ← (next.unread mem).head?
    return .special (.bank dst kind id (some (.indexed age upper.toNat))) (rest.unread mem)
  if plan.cursor age then
    let (selector,next) ← Reader.word? mem next
    let (argument,rest) ← Reader.word? mem next
    guard (selector ≠ 0 ∧ bindings[(selector-1)/2]? = some id.toUInt8)
    return .special (.bank dst kind id (some (.cursor selector argument))) (rest.unread mem)
  if plan.shortAge age then
    return .special (.bank dst kind id (some (.indexed age 0))) (next.unread mem)
  let (n,rest) ← Reader.word? mem next
  return .special (.bank dst kind id (some (.indexed age n))) (rest.unread mem)

def scanFields (plan : Rules) (bindings : Bytes) (dst kind : Nat) (mem : Bytes) (r : Reader) : Option Frame := do
  let (id,tail) ← index plan kind mem r
  after plan bindings dst kind id mem tail

private theorem index_bind {mem : Bytes} {r : Reader} {max : Nat} (live : r.Live mem max)
    (kind : Nat) {f : Nat × Reader → Option α} {g : Nat × Bytes → Option α}
    (step : ∀ id next, Reader.Live next mem max → f (id,next) = g (id,next.unread mem)) :
    (index rules kind mem r >>= f) = ((if kind ≥ 0xa0 then
      match r.unread mem with | [] => none | b::bs => some (b.toNat,bs)
      else some (kind%16,r.unread mem)) >>= g) := by
  by_cases ext : kind ≥ 160
  · simp only [index,fields,ext,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    simp only [bind,Option.bind_assoc]
    refine (Reader.byte_bind live (g := fun p => g (p.1.toNat,p.2)) ?_).trans ?_
    · exact fun b next valid => step b.toNat next valid
    · cases r.unread mem <;> rfl
  · simp only [index,fields,ext,decide_false,Bool.not_false,↓reduceIte]
    exact step (kind%16) r live

private theorem after_eq {mem : Bytes} {r : Reader} {max : Nat} (live : r.Live mem max)
    (bindings : Bytes) (dst kind id : Nat) : after rules bindings dst kind id mem r = bankBody bindings dst kind id (r.unread mem) ReleaseBatch.u32 := by
  by_cases form : kind / 16 = 4 || (kind = 0xa0 || kind = 166)
  · have disj : kind/16 = 4 ∨ kind = 160 ∨ kind = 166 := by simpa using form
    have neg : ¬((kind/16 ≠ 4 ∧ kind ≠ 160) ∧ kind ≠ 166) := by omega
    simp [after,fields,Nat.shiftRight_eq_div_pow,neg]
    refine (Reader.byte_bind live (g := fun p => bankBody bindings dst kind id (p.1::p.2) ReleaseBatch.u32) ?_).trans
      (by cases r.unread mem <;> simp [bankBody,form])
    intro age next valid
    by_cases packed : 240 ≤ age.toNat ∧ age.toNat ≤ 247
    · simp only [bankBody,form,packed,↓reduceIte]
      have hit := Reader.take_spec 1 valid
      generalize Reader.take? 1 next = result at hit ⊢
      cases xs : next.unread mem with
      | nil => rw [xs] at hit; cases hit; rfl
      | cons b tail =>
        rw [xs] at hit
        cases hit with
        | @some rest _ pair => simp [pair.2]
    simp only [packed,↓reduceIte]
    by_cases cursor : age = 248
    · subst age
      simp only [bankBody,form,packed,↓reduceIte]
      apply Reader.u32_bind valid
      intro sel middle mid
      apply Reader.u32_bind mid
      intros
      rfl
    simp only [cursor,↓reduceIte]
    by_cases esc : age = 255
    · subst age
      simp only [bankBody,form,↓reduceIte]
      apply Reader.u32_bind valid
      intros
      rfl
    · have byte : age.toNat ≠ 255 := fun he => esc (UInt8.toNat_inj.mp he)
      simp [bankBody,form,packed,cursor,byte,esc]
  · have fail : (kind/16 ≠ 4 ∧ kind ≠ 160) ∧ kind ≠ 166 := by simpa [and_assoc] using form
    simp [after,bankBody,fields,Nat.shiftRight_eq_div_pow,fail]

theorem scanFields_eq {mem : Bytes} {r : Reader} {max : Nat} (live : r.Live mem max)
    (bindings : Bytes) {dst : Nat} (reg : dst < 15) (kind : Nat) :
    scanFields rules bindings dst kind mem r = bankFrame bindings dst kind (r.unread mem) := by
  simp only [scanFields,bankFrame,guard,reg,↓reduceIte,pure,bind,Option.bind_some]
  refine (index_bind live kind (g := fun p => bankBody bindings dst kind p.1 p.2 ReleaseBatch.u32) ?_).trans ?_
  · intro id next valid
    exact after_eq valid bindings dst kind id
  · split <;> cases r.unread mem <;> rfl

end RegScript.CSource.BankScan
