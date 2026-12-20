import RegScript.CSource.Memory.Fields
import RegScript.CSource.Header.Bank
import RegScript.CSource.Header.BankRead
import RegScript.ReleaseControl
import RegScript.CSource.Walk.Code

namespace RegScript.CSource.BankScan
open ReleaseControl
open HeaderBankRead (Rules rules fields)
open RestrictedC.Verifier.Walk (scanDequeOp)

theorem read_iff (t : Tree) : Clang.read t = Dispatch.lookup "scan_deque_op" ↔
    t = scanDequeOp.tree false :=
  Dispatch.generator_iff (Walk.generated scanDequeOp ⟨9,by decide⟩ rfl) t

theorem selected : (Dispatch.lookup "scan_deque_op").bind HeaderBankRead.decode = some rules := by
  rw [← (read_iff _).mpr rfl,HeaderBankRead.round_trip]

/-- Structural scanning only tests the existence of the explicit bank byte.
Use its immutable contents when annotating the successfully framed atom. -/
private def index (plan : Rules) (kind : Nat) (mem : Bytes) (r : Reader) : Option (Nat × Reader) := do
  if !plan.explicitId kind then return (kind%16,r)
  let next ← Reader.take? 1 r
  let id ← (r.unread mem).head?
  return (id.toNat,next)

private def after (plan : Rules) (dst kind id : Nat) (mem : Bytes) (r : Reader) : Option Frame := do
  if plan.immediate kind then
    return .special (.bank dst kind id none) (r.unread mem)
  let (age,next) ← Reader.byte? mem r
  if plan.shortAge age then
    return .special (.bank dst kind id (some (age,0))) (next.unread mem)
  let (n,rest) ← Reader.word? mem next
  return .special (.bank dst kind id (some (age,n))) (rest.unread mem)

private def finish (frame : Option Frame) : Option Frame :=
  match HeaderBank.plan.result frame.isSome with
  | .complete => frame
  | .marker => some (.ordinary .success)
  | .invalid | .more => none

theorem finish_eq (frame : Option Frame) : finish frame = frame := by
  cases frame <;> simp [finish,HeaderBank.result_eq]

def operands (dst kind : Nat) (mem : Bytes) (r : Reader) : Option Frame := do
  guard (!HeaderBank.plan.rejects dst (cEnumValue! "RS_REGISTERS"))
  let plan := ((Dispatch.lookup "scan_deque_op").bind HeaderBankRead.decode).get
    (Option.isSome_of_eq_some selected)
  finish do
    let (id,tail) ← index plan kind mem r
    after plan dst kind id mem tail

private theorem index_bind {mem : Bytes} {r : Reader} {max : Nat} (live : r.Live mem max)
    (kind : Nat) {f : Nat × Reader → Option α} {g : Nat × Bytes → Option α}
    (step : ∀ id next, Reader.Live next mem max → f (id,next) = g (id,next.unread mem)) :
    (index rules kind mem r >>= f) = ((if kind ≥ 0xa0 then
      match r.unread mem with | [] => none | b::bs => some (b.toNat,bs)
      else some (kind%16,r.unread mem)) >>= g) := by
  by_cases ext : kind ≥ 160
  · simp only [index,fields,ext,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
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
  · simp only [index,fields,ext,decide_false,Bool.not_false,↓reduceIte]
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
    (dst kind id : Nat) : after rules dst kind id mem r = spec dst kind id (r.unread mem) := by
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
  simp only [operands,Option.get_of_eq_some _ selected,finish_eq]
  by_cases reg : dst < 15
  · simp only [bankFrame,guard,allowed,reg,↓reduceIte,pure,bind,Option.bind_some]
    refine (index_bind live kind (g := fun p => spec dst kind p.1 p.2) ?_).trans ?_
    · intro id next valid
      exact after_eq valid dst kind id
    · split <;> cases r.unread mem <;> rfl
  · simp [bankFrame,reg,guard,failure,allowed]

end RegScript.CSource.BankScan
