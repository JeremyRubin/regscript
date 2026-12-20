import RegScript.CSource.Hash.Policy

namespace RegScript.CSource.PolicyExec.Hash
open VM Digest PolicyHash

def compute (ctx : Context) (first last : HashAlgorithm) (double : Bool) (bs : Bytes) := do
  let input ← if double then Digest.call ctx first [bs] else some bs
  Digest.call ctx last [input]

inductive Kind where | ripemd160 | sha1 | hash256 | hash160

def Kind.code : Kind → UInt8
  | .ripemd160 => 0x0c | .sha1 => 0x0d | .hash256 => 0x0e | .hash160 => 0x0f

def Kind.first : Kind → HashAlgorithm
  | .ripemd160 => .ripemd160 | .sha1 => .sha1 | _ => .sha256

def Kind.last : Kind → HashAlgorithm
  | .sha1 => .sha1 | .hash256 => .sha256 | _ => .ripemd160

theorem compute_eq (k : Kind) (ctx : Context) (bs : Bytes) :
    compute ctx k.first k.last (k.first == .sha256) bs = hashValue ctx k.code bs := by
  cases k <;> simp [compute, Kind.code, Kind.first, Kind.last, hashValue, Digest.call_eq,
    HashAlgorithm.width, HashAlgorithm.run]

theorem choose (k : Kind) : plan k.code = some (k.first,k.last) := by
  cases k <;> rfl

def calls (first : HashAlgorithm) :=
  if first == .sha256 then rules.calls.1 else rules.calls.2

def resultSize (last : HashAlgorithm) :=
  if last == .sha256 then rules.output.1 else rules.output.2

/-- Every inner span is completely filled by the first digest. The final
span has exactly the width of the last callback's output. -/
theorem spans (k : Kind) :
    (calls k.first = rules.inner.1 → rules.inner.2 = k.first.width) ∧
    resultSize k.last = k.last.width ∧ resultSize k.last ≤ 32 := by
  cases k <;> simp [Kind.first, Kind.last, calls, resultSize, costs.1, widths.1, widths.2, HashAlgorithm.width]

structure Charge where
  ticks : Nat
  calls : Nat
  blocks : Nat

def charge (first last : HashAlgorithm) (len : Nat) : Charge :=
  let n := calls first
  let logical := CSource.Compute.blocks len + n - rules.subtract
  let r := if first == .ripemd160 then logical else if last == .ripemd160 then 1 else 0
  ⟨n + logical + (r + (rules.divisor-1)) / rules.divisor, n, logical⟩

theorem charge_eq (k : Kind) (len : Nat) : (charge k.first k.last len).ticks = policyHashWork k.code len := by
  cases k <;> simp [Kind.first, Kind.last, Kind.code, charge, calls, costs.1, costs.2.1, costs.2.2,
    CSource.Compute.blocks_eq, RegScript.Compute.blocks, policyHashWork] <;> omega

/-- Only HASH256 survives the declared scanner. Resolve its switch arm
once for both the pre-call debit and the post-call receipt. -/
def selected := (plan 0x0e).get (by rw [show plan 0x0e = _ from choose .hash256]; rfl)

theorem selected_eq : selected = (.sha256,.sha256) := by rfl

def meter (len : Nat) := charge selected.1 selected.2 len

theorem meter_eq (len : Nat) :
    meter len = ⟨policyHashWork 0x0e len,2,VM.blocks len + 1⟩ := by
  have ticks := charge_eq .hash256 len
  rw [meter, selected_eq]
  simp only [Kind.first, Kind.last, Kind.code] at ticks
  rw [← ticks]
  simp [charge, calls, costs.1, costs.2.1, CSource.Compute.blocks_eq, RegScript.Compute.blocks, VM.blocks]

def hash256 (ctx : Context) (bs : Bytes) :=
  compute ctx selected.1 selected.2 (calls selected.1 == rules.inner.1) bs

theorem hash256_eq (ctx : Context) (bs : Bytes) : hash256 ctx bs = hashValue ctx 0x0e bs := by
  rw [hash256, selected_eq, calls, costs.1, widths.1]
  exact compute_eq .hash256 ctx bs

end RegScript.CSource.PolicyExec.Hash
