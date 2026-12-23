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

theorem yes_fits (abi : WordABI) (n len pc : UInt64) :
    first (code abi) n len pc = guard (n ≤ len - pc) := by cases abi <;> rfl

theorem no_fits (abi : WordABI) (n len : UInt64) (mid : UInt32) :
    second (code abi) n len mid = guard (n ≤ len - mid.toUInt64) := by cases abi <;> rfl

theorem midpoint_eq (abi : WordABI) (start yesSize : UInt64) :
    midpoint (code abi) start yesSize = some (start + yesSize).toUInt32 := by
  cases abi <;> rfl

/-- A live reader has no unsigned underflow. The first guard proves
the split fits before the cast, even for hostile CompactSize inputs. -/
theorem bounds_eq (abi : WordABI) (pc len yes no : Nat)
    (live : pc ≤ len) (narrow : len < 2^32) (y : yes < 2^64) (n : no < 2^64) :
    bounds (code abi) pc.toUInt64 len.toUInt64 yes.toUInt64 no.toUInt64 =
      if yes ≤ len - pc then guard (no ≤ len - (pc + yes)) else none := by
  have p : pc.toUInt64.toNat = pc := UInt64.toNat_ofNat_of_lt' (by change pc < 2^64; omega)
  have l : len.toUInt64.toNat = len := UInt64.toNat_ofNat_of_lt' (by change len < 2^64; omega)
  have le : pc.toUInt64 ≤ len.toUInt64 := by rw [UInt64.le_iff_toNat_le,p,l]; exact live
  have first_ok : yes.toUInt64 ≤ len.toUInt64 - pc.toUInt64 ↔ yes ≤ len - pc := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ le, p, l, UInt64.toNat_ofNat_of_lt' y]
  simp only [bounds,yes_fits,midpoint_eq,no_fits,bind,guard,pure,first_ok,Option.bind_some]
  split
  · next ok =>
      have mid : (pc.toUInt64 + yes.toUInt64).toUInt32.toUInt64.toNat = pc + yes := by
        rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_add, p, UInt64.toNat_ofNat_of_lt' y]
        omega
      have room : (pc.toUInt64 + yes.toUInt64).toUInt32.toUInt64 ≤ len.toUInt64 := by
        rw [UInt64.le_iff_toNat_le,mid,l]; omega
      simp only [Option.bind_some, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ room,
        UInt64.toNat_ofNat_of_lt' n, mid, l]
  · rfl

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

theorem packedCondition_eq (abi : WordABI) (selector : UInt8) (xs : List UInt8) :
    packedCondition (code abi) selector xs =
      if (decide (selector.toNat < 15) || decide (selector.toNat ≥ 64)) && xs.length != 8
      then none
      else if decide (selector.toNat < 32) || decide (selector.toNat ≥ 48)
      then some (xs.any (· != 0)) else some false := by
  cases abi <;> rfl

theorem install_eq (abi : WordABI) (parent : UInt64) (start yesSize noSize : Nat) (takeYes : Bool) :
    let mid := (start + yesSize).toUInt32
    let stop := (mid.toNat + noSize).toUInt32
    install (code abi) parent start.toUInt64 yesSize.toUInt64 noSize.toUInt64 takeYes =
      some (⟨parent.toUInt32,stop,0,0,0⟩, if takeYes then start.toUInt64 else mid.toUInt64,
        if takeYes then mid.toUInt64 else stop.toUInt64) := by
  have add32 (x y : Nat) : (x.toUInt64 + y.toUInt64).toUInt32 = (x + y).toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp <;> omega
  have widen (x : UInt32) : x.toNat.toUInt64 = x.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp
  dsimp only
  rw [← add32 start yesSize, ← add32, widen]
  cases abi <;> cases takeYes <;> rfl

end RegScript.CSource.FrameBranch.IR
