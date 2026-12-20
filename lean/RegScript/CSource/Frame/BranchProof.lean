import RegScript.CSource.Frame.BranchIR
import RegScript.CSource.Clang.Canonical

namespace RegScript.CSource.FrameBranch.IR
open RestrictedC.Verifier (WordABI)
open RestrictedC.Verifier.Walk (enterBranch)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def parts (abi : WordABI) := read (Clang.Canonical.program abi enterBranch)

theorem decoded (abi : WordABI) : (parts abi).isSome = true := by cases abi <;> rfl

def code (abi : WordABI) := (parts abi).get (decoded abi)

theorem round_trip (abi : WordABI) :
    (Clang.read (enterBranch.tree false abi)).bind read = some (code abi) := by
  cases abi <;> rfl

theorem yes_fits (abi : WordABI) (n room : Nat) :
    first (code abi) n room = guard (n ≤ room) := by cases abi <;> rfl

theorem no_fits (abi : WordABI) (n room : Nat) :
    second (code abi) n room = guard (n ≤ room) := by cases abi <;> rfl

theorem midpoint_eq (abi : WordABI) (start yesSize : Nat) :
    midpoint (code abi) start yesSize = some (start + yesSize).toUInt32 := by
  cases abi <;> rfl

theorem scan_first (abi : WordABI) : scan (code abi) = some true := by cases abi <;> rfl

theorem condition_eq (abi : WordABI) (xs : List UInt8) :
    condition (code abi) xs = match xs with | [] => some false | [1] => some true | _ => none := by
  cases xs with
  | nil => cases abi <;> rfl
  | cons x rest =>
    have nonempty : condition (code abi) (x::rest) = (do
        let test := if (x::rest).length != 1 then some true else some (x.toNat != 1)
        let invalid ← test
        guard (!invalid)
        return true) := by cases abi <;> rfl
    rw [nonempty]
    cases rest with
    | nil =>
      have one : x.toNat = 1 ↔ x = 1 := by rw [← UInt8.toNat_inj (a := x) (b := 1)]; rfl
      by_cases h : x = 1 <;> simp [h,one,guard]
    | cons => simp [guard]

theorem install_eq (abi : WordABI) (parent : UInt64) (start yesSize noSize : Nat) (takeYes : Bool) :
    let mid := (start + yesSize).toUInt32
    let stop := (mid.toNat + noSize).toUInt32
    install (code abi) parent start yesSize noSize takeYes =
      some (⟨parent.toUInt32,stop,0,0,0⟩, if takeYes then start.toUInt64 else mid.toUInt64,
        if takeYes then mid.toUInt64 else stop.toUInt64) := by
  cases abi <;> cases takeYes <;> rfl

end RegScript.CSource.FrameBranch.IR
