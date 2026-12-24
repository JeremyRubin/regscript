import WalkExecRejectRange

/-! Rewind only as far as the failing ordinal. The number of
  earlier visits can be smaller than the number of rewinds left. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid stop pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}
open ReleaseBatch
variable {policy take depth cost ticks : Nat} {file : Register → Bytes}
  {banks : List ReleaseMachine.Bank} {answers : UInt8 → Option Nat → Option Bool}

theorem AtRange.rejectVisit {x : Prefix} {bad skip : Nat} {fees dispatches : Nat → Nat}
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      (cur.repeatBody x) fs (repeatFrame cur x ids left :: frames) (ord.toNat::ids) m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (entry : DequeCaller domain v caller pc)
    (positive : x.width.toNat ≠ 0) (bound : bad ≤ x.last.toNat)
    (target : ord.toNat + skip = bad) (room : skip ≤ left)
    (body : ∀ {a work calls left} {ord : UInt8}, ord.toNat < bad → RangeWrites v a m →
      AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.repeatBody x) fs (repeatFrame cur x ids left :: frames) (ord.toNat::ids) a work calls →
      ChargedRun text domain s v caller pc a site owner work calls (fees ord.toNat) (dispatches ord.toNat)
        (WithInactive True v (ord.toNat::ids) (AtRange text domain s v caller pc site start owner
          program count addr bytes (cur.bodyEnd x) fs (repeatFrame cur x ids left :: frames)
          (ord.toNat::ids))))
    (stop : ∀ {a work calls left}, RangeWrites v a m →
      AtRange text domain s v caller pc site start owner program count addr bytes
        (cur.repeatBody x) fs (repeatFrame cur x ids left :: frames) (bad::ids) a work calls →
      ∃ z, ThroughFree text domain s v caller pc z site owner false) :
    ∃ z, ThroughFree text domain s v caller pc z site owner false := by
  induction skip generalizing m work calls ord left with
  | zero =>
    rw [Nat.add_zero] at target
    rw [target] at before
    exact stop (.refl _ _) before
  | succ skip ih =>
    obtain ⟨left, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show left ≠ 0 by omega)
    apply (body (by omega) (.refl _ _) before).reject
    rintro a u c writes ⟨after, _⟩
    obtain ⟨b, same, walk, data⟩ := after.1.repeatRewind code.resume code.driver
      entry after.2 positive
    have next : (ord+1).toNat = ord.toNat+1 := by
      have := x.last.toNat_lt
      rw [UInt8.toNat_add, UInt8.toNat_one, Nat.mod_eq_of_lt (by omega)]
    exact ih (ord := ord+1) ⟨walk, data⟩ (by omega) (by omega)
      (fun earlier change => body earlier (change.trans (same.range.trans writes)))
      (fun change => stop (change.trans (same.range.trans writes)))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
