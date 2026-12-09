import RegScript.CSourceFrontend
import RegScript.CControl

namespace RegScript.CSource.Charge
open VM

private structure Imported (α : Type) (decl : String) (render : α → String) where
  body : α
  source_eq : decl = render body

/-- The bias is subtracted in size_t before unsigned division. -/
private def renderUnits (bias : Nat) :=
  "static inline size_t units(size_t n, size_t width) {\n    return (n + width - " ++
    toString bias ++ ") / width;\n}"

private def unitsBody : Imported Nat (cFunction! "units") renderUnits := ⟨1, by decide +kernel⟩

inductive SizeABI where | word32 | word64

private def SizeABI.bits : SizeABI → Nat
  | .word32 => 32 | .word64 => 64

def spanUnits (abi : SizeABI) (length width : Nat) : Nat :=
  let n := BitVec.ofNat abi.bits length
  let w := BitVec.ofNat abi.bits width
  ((n + w - BitVec.ofNat abi.bits unitsBody.body).udiv w).toNat

/-- C size_t addition, subtraction and division give the reference cost
for every permitted value length on both supported ABIs. -/
theorem spanUnits_eq (abi : SizeABI) (n : Nat) (bound : n ≤ 520) :
    spanUnits abi n 8 = VM.units n := by
  have table : ∀ i : Fin 521, spanUnits .word32 i.val 8 = VM.units i.val ∧
      spanUnits .word64 i.val 8 = VM.units i.val := by decide +kernel
  have both := table ⟨n, by omega⟩
  cases abi
  · exact both.1
  · exact both.2

structure Work where
  spent : UInt32
  remaining : UInt32
  deriving DecidableEq, Repr

private inductive Field where | spent | remaining
private def Field.spelling : Field → String
  | .spent => "m->result.spent" | .remaining => "m->result.remaining"

private def Field.get : Field → Work → UInt32
  | .spent, w => w.spent | .remaining, w => w.remaining

private def Field.set : Field → Work → UInt32 → Work
  | .spent, w, n => {w with spent := n}
  | .remaining, w, n => {w with remaining := n}

private inductive DebitStmt where
  | returnIfGreater (field : Field) (value : Bool)
  | add (field : Field)
  | sub (field : Field)
  | ret (value : Bool)

private def digit (b : Bool) := if b then "1" else "0"

private def DebitStmt.render : DebitStmt → String
  | .returnIfGreater f b => "    if (n > " ++ f.spelling ++ ")\n        return " ++ digit b ++ ";\n"
  | .add f => "    " ++ f.spelling ++ " += (uint32_t)n;\n"
  | .sub f => "    " ++ f.spelling ++ " -= (uint32_t)n;\n"
  | .ret b => "    return " ++ digit b ++ ";\n"

private def renderDebit (body : List DebitStmt) :=
  "static inline _Bool debit(Machine *m, size_t n) {\n" ++ String.join (body.map DebitStmt.render) ++ "}"

/-- The typed subobject addresses used by debit are ordinary uint32_t
members of a machine's result struct. The embedding trusts the C11 types
provided by stdint.h. -/
private structure DebitBody (decl machine result : String) where
  body : List DebitStmt
  source_eq : decl = renderDebit body
  machine_type : machine =
    r#"struct {
    RsWorkspace *w;
    const RsVerifier *v;
    RsResult result;
    Reader stream;
    uint16_t main_count;
    uint16_t alt_count;
    uint16_t used;
    uint16_t free_head;
    uint8_t ordinal;
    _Bool in_loop;
    uint32_t site;
    uint8_t cached_flags;
    uint8_t digests[7][32];
    RsCurve curve;
}"#
  result_type : result =
    r#"struct {
    uint32_t spent;
    uint32_t remaining;
    uint32_t dispatches;
    uint32_t hash_calls;
    uint32_t hash_blocks;
}"#

private def debitBody : DebitBody (cFunction! "debit") (cFunction! "Machine") (cFunction! "RsResult") :=
  ⟨[.returnIfGreater .remaining false, .sub .remaining, .add .spent, .ret true], by decide +kernel, rfl, rfl⟩

private def runDebit (n : Nat) : List DebitStmt → Work → Option (Bool × Work)
  | [], _ => none
  | .ret b :: _, w => some (b, w)
  | .returnIfGreater f b :: body, w =>
    if n > (f.get w).toNat then some (b, w) else runDebit n body w
  | .add f :: body, w => runDebit n body (f.set w (f.get w + n.toUInt32))
  | .sub f :: body, w => runDebit n body (f.set w (f.get w - n.toUInt32))

/-- The only C stores here are the two uint32_t fields of one valid machine. -/
def debit (amount : Nat) (w : Work) := runDebit amount debitBody.body w

theorem debit_eq (amount : Nat) (w : Work) :
    debit amount w =
      (if amount > w.remaining.toNat then some (false, w)
       else some (true, ⟨w.spent + amount.toUInt32, w.remaining - amount.toUInt32⟩)) := by
  by_cases enough : amount > w.remaining.toNat <;> simp [debit, debitBody, runDebit, Field.get, Field.set, enough]

/-- On a funded input both C counters represent the exact natural-number update. -/
theorem debit_accounting (w : Work) (amount : Nat)
    (budget : w.spent.toNat + w.remaining.toNat < 2^32) (funded : amount ≤ w.remaining.toNat) :
    ∃ next, debit amount w = some (true, next) ∧
      next.spent.toNat = w.spent.toNat + amount ∧
      next.remaining.toNat = w.remaining.toNat - amount := by
  have fits : amount < 2^32 := by have := w.remaining.toNat_lt; omega
  have value : amount.toUInt32.toNat = amount := UInt32.toNat_ofNat_of_lt' fits
  have le : amount.toUInt32 ≤ w.remaining := by simpa [UInt32.le_iff_toNat_le, value] using funded
  rw [debit_eq, if_neg (Nat.not_lt_of_ge funded)]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp only [UInt32.toNat_add, value]
    exact Nat.mod_eq_of_lt (by omega)
  · simp [UInt32.toNat_sub_of_le _ _ le, value]

private structure RepeatCall where
  minimum : Nat
  width : Nat

private def renderRepeat (c : RepeatCall) :=
  "static _Bool charge_repeat(Machine *m, uint8_t count, uint8_t length) {\n    return count >= " ++
    toString c.minimum ++ " && length && debit(m, units(length, " ++ toString c.width ++ "));\n}"

private def chargeBody : Imported RepeatCall (cFunction! "charge_repeat") renderRepeat :=
  ⟨⟨2, 8⟩, by decide +kernel⟩

/-- The imported short-circuit guard calls the imported units and debit bodies
only for a nonempty repeating body and a sufficient iteration count. -/
def chargeRepeat (abi : SizeABI) (count length : UInt8) (w : Work) : Option (Bool × Work) :=
  if count.toNat < chargeBody.body.minimum || length == 0 then some (false, w)
  else debit (spanUnits abi length.toNat chargeBody.body.width) w

private theorem units_eq (abi : SizeABI) (length : UInt8) :
    spanUnits abi length.toNat chargeBody.body.width = VM.units length.toNat := by
  have table : ∀ i : Fin 256,
      spanUnits .word32 i.val chargeBody.body.width = VM.units i.val ∧
      spanUnits .word64 i.val chargeBody.body.width = VM.units i.val := by decide +kernel
  have h := table ⟨length.toNat, length.toNat_lt⟩
  cases abi
  · simpa using h.1
  · simpa using h.2

/-- Every count and length on both size_t widths has the reference cost.
A failed guard or debit leaves both counters untouched. -/
theorem repeat_eq (abi : SizeABI) (count length : UInt8) (w : Work) :
    chargeRepeat abi count length w =
      let cost := (CControl.repeatCharge count length).toNat
      if cost = 65535 ∨ w.remaining.toNat < cost then some (false, w)
      else some (true, ⟨w.spent + cost.toUInt32, w.remaining - cost.toUInt32⟩) := by
  rw [CControl.charge_correct]
  rw [chargeRepeat, units_eq, debit_eq]
  simp only [chargeBody]
  have len := length.toNat_lt
  by_cases good : 2 ≤ count.toNat ∧ 0 < length.toNat
  · have small : VM.units length.toNat ≠ 65535 := by simp only [VM.units]; omega
    have z : length ≠ 0 := by intro eq; simp [eq] at good
    simp [good, Nat.not_lt_of_ge good.1, z, small]
  · have h : count.toNat < 2 ∨ length = 0 := by
      by_cases c : count.toNat < 2
      · exact .inl c
      · right; apply UInt8.toNat_inj.mp; change length.toNat = 0; omega
    rcases h with h | h <;> simp [h, good]

end RegScript.CSource.Charge
