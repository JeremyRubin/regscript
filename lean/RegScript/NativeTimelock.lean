import RegScript.NativeMachine
import RegScript.COperand
import RegScript.CTimelock

namespace RegScript.Native.Resident
open VM CTimelock

private def versionWord (ctx : Context) : UInt32 :=
  UInt32.ofNat (ctx.version % (2^32)).toNat

private theorem versionWord_eq (ctx : Context) :
    (versionWord ctx).toNat = (ctx.version % (2^32)).toNat := by
  apply UInt32.toNat_ofNat_of_lt'
  have pos := Int.emod_nonneg ctx.version (b := 2^32) (by decide)
  have lt := Int.emod_lt ctx.version (b := 2^32) (by decide)
  change (ctx.version % 4294967296).toNat < 4294967296
  omega

/-- The four structured timelocks read a resident operand, reject
noncanonical amounts and leave the workspace intact after dispatch. -/
def timelock (s : Resident) (ctx : Context) (ord : Option Nat) (mode : Mode) (sel : UInt8) :
    Option Resident := do
  let paid ← s.debit 1
  let bytes ← operandValue paid.view ord.isSome (UInt8.ofNat (ord.getD 0)) sel
  let amount ← amountBits bytes
  guard (allowed mode.op (versionWord ctx) ctx.lockTime ctx.sequence amount)
  return paid

theorem timelock_step {ctx : Context} {budget : UInt32} {s : Resident} (h : s.Valid ctx budget)
    (frame : ExecFrame) (pc : Nat) (mode : Mode) (sel : UInt8) :
    Option.Rel (fun next logical => next.Valid ctx budget ∧ next.view = logical)
      (s.timelock ctx frame.ordinals.head? mode sel)
      (execInstr ctx frame (.op pc 0xb0 [mode.op, sel]) s.view) := by
  rw [raw_exec mode ctx frame pc sel s.view (versionWord ctx) (versionWord_eq ctx).symm]
  simp only [timelock, ← debit_view]
  cases payment : s.debit 1 with
  | none => exact .none
  | some paid =>
    have ok := debit_valid h payment
    obtain ⟨_, owns⟩ := ok.ownership
    simp only [Option.map_some, bind, Option.bind_some, operandValue_eq paid.view _ _ sel owns.named]
    have source : paid.view.source (if frame.ordinals.head?.isSome then
        some (UInt8.ofNat (frame.ordinals.head?.getD 0)).toNat else none) sel =
        paid.view.source frame.ordinals.head? sel := by
      cases ho : frame.ordinals.head? with
      | none => rfl
      | some i =>
        have wrap : UInt8.ofNat (i % 256) = UInt8.ofNat i := by apply UInt8.toNat.inj; simp
        simp [Machine.source, wrap]
    rw [source]
    cases src : paid.view.source frame.ordinals.head? sel with
    | none => exact .none
    | some bytes =>
      simp only [Option.bind_some]
      cases amount : amountBits bytes with
      | none => exact .none
      | some n =>
        simp only [Option.bind_some]
        cases conditions : allowed mode.op (versionWord ctx) ctx.lockTime ctx.sequence n with
        | false => exact .none
        | true => exact .some ⟨ok, rfl⟩

end RegScript.Native.Resident
