import RegScript.CSource.ExecRange.Dispatch

namespace RegScript.CSource.StackMarker
open ReleaseControl (Directory Depth Instr Parsed Effects Invoke)
open ReleaseRoute (Arm route)

def stack : Arm → Bool
  | .depth | .stackAt | .toAlt | .fromAlt => true
  | _ => false

/-- Check the imported switch against the declared header predicate.
SLICE occupies 22 and 23. Only 24 through 26 remain markers. -/
theorem selected (kind : UInt8) :
    stack (route kind) = true ↔ 22 ≤ kind.toNat ∧ kind.toNat ≤ 26 := by
  rw [ReleaseRoute.route_eq]
  have all : ∀ i : Fin 256, stack (ReleaseRoute.wireArm i.val.toUInt8) = true ↔
      22 ≤ i.val ∧ i.val ≤ 26 := by decide +kernel
  simpa using all ⟨kind.toNat,kind.toNat_lt⟩

theorem frame (d : Directory) (definition : Bool) (loops : Nat) (h kind : UInt8)
    (rest : List UInt8) (pol : h.toNat / 16 = 11) (old : stack (route kind)) (reserved : 24 ≤ kind.toNat) :
    ReleaseControl.frame d definition loops h (kind :: rest) = some (.ordinary .success) := by
  obtain ⟨_,hi⟩ := (selected kind).mp old
  have marker : ReleaseControl.policyMarker kind.toNat := by
    have cases : kind.toNat = 24 ∨ kind.toNat = 25 ∨ kind.toNat = 26 := by omega
    rcases cases with e|e|e <;> rw [e] <;> decide
  have a : h ≠ 0x5c := by intro e; subst h; contradiction
  have b : h ≠ 0x5d := by intro e; subst h; contradiction
  have c : h ≠ 0x53 := by intro e; subst h; contradiction
  simp [ReleaseControl.frame,pol,marker,a,b,c]

/-- The main scan short circuits. Routine definitions cannot contain
a success marker. In neither case do the trailing bytes matter. -/
theorem scan (d : Directory) (definition : Bool) (fuel offset : Nat) (depth : Depth)
    (rev : List Instr) (h kind : UInt8) (rest : List UInt8)
    (pol : h.toNat / 16 = 11) (old : stack (route kind)) (reserved : 24 ≤ kind.toNat) :
    ReleaseControl.scanRange d definition (fuel+1) offset depth (h::kind::rest) rev =
      if definition then Parsed.invalid else Parsed.success := by
  rw [ReleaseControl.scanRange,frame d definition depth.loops h kind rest pol old reserved]

/-- Even if invoked without preflight, the physical header cannot
dispatch a stack operation, regardless of the supplied effects. -/
theorem no_dispatch (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Bool)
    (loops : Nat) (ords : List Nat) (ifs : Nat) (mem : List UInt8) (r : Reader) (s : σ)
    {max : Nat} (live : r.Live mem max) (narrow : max < 2^32)
    {h kind : UInt8} {rest : List UInt8} (wire : r.unread mem = h::kind::rest)
    (pol : h.toNat / 16 = 11) (old : stack (route kind)) (reserved : 24 ≤ kind.toNat) :
    ReleaseExecHeader.observe e call d definition loops ords ifs mem r s = none := by
  rw [ReleaseExecHeader.observe_eq _ _ _ _ _ _ _ _ _ _ live narrow,wire]
  cases paid : e.debit 1 s <;>
    simp [frame d definition loops h kind rest pol old reserved,ReleaseReplay.enter,paid]

theorem direct (fromC : Bool) (host : ReleaseMachine.Host) (ords : List Nat)
    (kind : UInt8) (dst : Nat) (old : stack (route kind)) :
    ReleaseMachine.runArm fromC host ords kind dst (route kind) = failure := by
  cases a : route kind <;> rw [a] at old <;> first | rfl | contradiction

end RegScript.CSource.StackMarker
