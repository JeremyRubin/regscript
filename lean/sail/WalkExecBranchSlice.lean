import WalkExecUnread
import WalkTruthResident

/-! Recover the selected range and the continuation from two
  CompactSize reads. Only the selected arm is active. Both arms
  still contribute to the saved return position. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

structure BranchPrefix where
  left : Nat
  right : Nat
  body : List UInt8

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}

namespace BranchPrefix

structure Read (x : BranchPrefix) (bs : List UInt8) : Prop where
  sizes : ∃ rest, VM.readCompact bs = some (x.left, rest) ∧
    VM.readCompact rest = some (x.right, x.body)
  valid : x.left+x.right ≤ x.body.length

def first (x : BranchPrefix) (len : Nat) := len-x.body.length
def splitPC (x : BranchPrefix) (len : Nat) := x.first len+x.left
def stop (x : BranchPrefix) (len : Nat) := x.splitPC len+x.right
def arm (x : BranchPrefix) (yes : Bool) :=
  if yes then x.body.take x.left else (x.body.drop x.left).take x.right
def tail (x : BranchPrefix) := (x.body.drop x.left).drop x.right

theorem Read.suffix (read : x.Read bs) : x.body <:+ bs := by
  obtain ⟨rest, first, second⟩ := read.sizes
  obtain ⟨p, _, rfl⟩ := Wire.compact_prefix _ _ _ first
  obtain ⟨q, _, rfl⟩ := Wire.compact_prefix _ _ _ second
  exact ⟨p ++ q, List.append_assoc _ _ _⟩

theorem Read.release (read : x.Read bs) (sel : UInt8) :
    ReleaseControl.branch (sel::bs) = some (.branch sel
      (1+1+Wire.compactWidth x.left+Wire.compactWidth x.right)
      (x.arm true) (x.arm false) x.tail) := by
  obtain ⟨rest, first, second⟩ := read.sizes
  have := read.valid
  simp [ReleaseControl.branch, first, second, Wire.span, arm, tail,
    Nat.min_eq_left (show x.left ≤ x.body.length by omega),
    Nat.min_eq_left (show x.right ≤ x.body.length-x.left by omega)]

end BranchPrefix

def Suspended.branchArm (cur : Suspended) (x : BranchPrefix) (yes : Bool) :=
  {cur with
    pos := if yes then x.first cur.len else x.splitPC cur.len
    len := if yes then x.splitPC cur.len else x.stop cur.len
    depth := cur.depth+1}

def Suspended.branchTail (cur : Suspended) (x : BranchPrefix) :=
  {cur with pos := x.stop cur.len}

theorem DriverState.suffix
    (state : DriverState domain v m (caller 11) program count cur fs)
    (suffix : body <:+ cur.rest program) :
    body.length ≤ cur.len ∧
    ((program.drop cur.first).drop (cur.len-body.length)).take body.length = body := by
  have size := state.unread
  have := state.bounds.1
  obtain ⟨pre, eq⟩ := suffix
  rw [← eq, List.length_append] at size
  refine ⟨by omega, ?_⟩
  have cut := congrArg (List.drop pre.length) eq
  rw [List.drop_left] at cut
  change body = (List.take (cur.len-cur.pos)
    ((program.drop cur.first).drop (0+cur.pos))).drop pre.length at cut
  rw [List.drop_take, List.drop_drop, show 0+cur.pos+pre.length = cur.len-body.length by omega,
    show cur.len-cur.pos-pre.length = body.length by omega] at cut
  exact cut.symm

theorem DriverState.branchSlices
    (state : DriverState domain v m (caller 11) program count cur fs)
    (head : cur.rest program = 0x53::sel::bs) (read : x.Read bs) :
    (cur.branchArm x yes).rest program = x.arm yes ∧
    (cur.branchTail x).rest program = x.tail ∧
    (cur.branchTail x).valid program := by
  obtain ⟨size, cut⟩ := state.suffix (body := x.body) (by
    rw [head]
    exact read.suffix.trans ((List.suffix_cons sel bs).trans (List.suffix_cons _ _)))
  have := read.valid
  refine ⟨?_, ?_, ?_, state.bounds.2⟩
  · cases yes
    · change ((program.drop cur.first).drop (0+x.splitPC cur.len)).take
        (x.stop cur.len-x.splitPC cur.len) = (x.body.drop x.left).take x.right
      conv => rhs; rw [← cut, List.drop_take, List.drop_drop, List.take_take,
        Nat.min_eq_left (by omega)]
      rw [Nat.zero_add, BranchPrefix.stop, Nat.add_sub_cancel_left]
      rfl
    change ((program.drop cur.first).drop (0+x.first cur.len)).take
      (x.splitPC cur.len-x.first cur.len) = x.body.take x.left
    conv => rhs; rw [← cut, List.take_take, Nat.min_eq_left (by omega)]
    rw [Nat.zero_add, BranchPrefix.splitPC, Nat.add_sub_cancel_left]
    rfl
  · change ((program.drop cur.first).drop (0+x.stop cur.len)).take (cur.len-x.stop cur.len) = _
    unfold BranchPrefix.tail
    conv => rhs; rw [← cut, List.drop_take, List.drop_drop, List.drop_take, List.drop_drop]
    rw [Nat.zero_add, BranchPrefix.stop, BranchPrefix.splitPC, BranchPrefix.first,
      show cur.len-(cur.len-x.body.length+x.left+x.right) = x.body.length-x.left-x.right by omega]
  change x.stop cur.len ≤ cur.len
  unfold BranchPrefix.stop BranchPrefix.splitPC BranchPrefix.first
  omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
