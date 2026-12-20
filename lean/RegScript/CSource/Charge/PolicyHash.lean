import RegScript.CSource.Charge.Hash
import RegScript.CSource.Hash.PolicyValue

namespace RegScript.CSource.PolicyExec.Hash
open Digest PolicyHash
open CSource.Charge (SizeABI spanUnits spanUnits_exact size_code)
open RestrictedC.Pricing (Op)

attribute [local irreducible] Price.pad CSource.Compute.code PolicyHash.rules

/-- The policy switch prices its second digest inline and narrows the
logical count to uint32_t only at the receipt update. -/
def wordCharge (abi : SizeABI) (first last : HashAlgorithm) (len : Nat) : Charge :=
  let n := calls first
  let padded := Price.pad abi len
  let logical := Op.sub.word abi.bits (Op.add.word abi.bits padded n) rules.subtract
  let r := if first == .ripemd160 then logical else if last == .ripemd160 then 1 else 0
  let work := Op.add.word abi.bits (Op.add.word abi.bits n logical) (spanUnits abi r rules.divisor)
  ⟨work,n,logical.toUInt32.toNat⟩

theorem wordCharge_eq (abi : SizeABI) (first last : HashAlgorithm) (len : Nat) (room : len ≤ 520) :
    wordCharge abi first last len = charge first last len := by
  have wide : 32 ≤ abi.bits := by cases abi <;> decide
  have pad := Price.pad_eq abi len (by omega)
  have padNat : CSource.Compute.blocks len = VM.blocks len := CSource.Compute.blocks_eq len
  have blocks : VM.blocks len ≤ 9 := by unfold VM.blocks; omega
  let n := calls first
  have count : 1 ≤ n ∧ n ≤ 2 := by
    unfold n calls
    rw [costs.1]
    split <;> decide
  let logical := VM.blocks len + n - 1
  have bound : logical ≤ 10 := by unfold logical; omega
  let r := if first == .ripemd160 then logical else if last == .ripemd160 then 1 else 0
  have extra : r ≤ 10 := by unfold r; split; exact bound; split <;> decide
  have plus (a b : Nat) (small : a + b < 2^31) : Op.add.word abi.bits a b = a + b :=
    (Op.add.exact wide (by omega) (by omega) small).1
  have minus : Op.sub.word abi.bits (VM.blocks len + n) 1 = logical :=
    (Op.sub.exact wide (by omega) (by decide) (by change 1 ≤ VM.blocks len + n; omega)).1
  have fee : spanUnits abi r 4 = (r + (4-1)) / 4 := by
    rw [spanUnits_exact _ _ _ (by decide) (by omega),size_code,RestrictedC.units_eval]
    omega
  have cast : logical.toUInt32.toNat = logical := Nat.mod_eq_of_lt (by omega)
  rw [wordCharge,charge,pad,padNat,costs.2.1,costs.2.2]
  rw [plus (VM.blocks len) n (by omega),minus,cast,fee,plus n logical (by omega),
    plus (n + logical) ((r + (4-1)) / 4) (by omega)]

def wordMeter (abi : SizeABI) (len : Nat) :=
  wordCharge abi selected.1 selected.2 len

theorem wordMeter_eq (abi : SizeABI) (len : Nat) (room : len ≤ 520) :
    wordMeter abi len = meter len := wordCharge_eq abi _ _ _ room

end RegScript.CSource.PolicyExec.Hash
