import RegScript.CSource.ExecRange.Dispatch

namespace RegScript.CSource.StackMarker
open ReleaseControl (Directory Depth Instr Parsed Effects Invoke)
open ReleaseRoute (Arm route)

def stack : Arm → Bool
  | .depth | .stackAt | .toAlt | .fromAlt => true
  | _ => false

/-- Check the imported switch against the declared header predicate.
The five old stack opcodes cannot dispatch as ordinary handlers. -/
theorem selected (kind : UInt8) :
    stack (route kind) = true ↔ 22 ≤ kind.toNat ∧ kind.toNat ≤ 26 := by
  rw [ReleaseRoute.route_eq]
  have all : ∀ i : Fin 256, stack (ReleaseRoute.wireArm i.val.toUInt8) = true ↔
      22 ≤ i.val ∧ i.val ≤ 26 := by decide +kernel
  simpa using all ⟨kind.toNat,kind.toNat_lt⟩

theorem frame (d : Directory) (definition : Bool) (loops : Nat) (h kind : UInt8)
    (rest : List UInt8) (pol : h.toNat / 16 = 11) (old : stack (route kind)) :
    ReleaseControl.frame d definition loops h (kind :: rest) = some (.ordinary .success) := by
  obtain ⟨lo,hi⟩ := (selected kind).mp old
  have marker : ReleaseControl.policyMarker kind.toNat := by
    simp [ReleaseControl.policyMarker,lo,hi]
  simp [ReleaseControl.frame,pol,marker]

/-- The main scan short circuits. Routine definitions cannot contain
a success marker. In neither case do the trailing bytes matter. -/
theorem scan (d : Directory) (definition : Bool) (fuel offset : Nat) (depth : Depth)
    (rev : List Instr) (h kind : UInt8) (rest : List UInt8)
    (pol : h.toNat / 16 = 11) (old : stack (route kind)) :
    ReleaseControl.scanRange d definition (fuel+1) offset depth (h::kind::rest) rev =
      if definition then Parsed.invalid else Parsed.success := by
  rw [ReleaseControl.scanRange,frame d definition depth.loops h kind rest pol old]

/-- Even if invoked without preflight, the physical header cannot
dispatch a stack operation, regardless of the supplied effects. -/
theorem no_dispatch (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Bool)
    (loops : Nat) (ords : List Nat) (ifs : Nat) (mem : List UInt8) (r : Reader) (s : σ)
    {max : Nat} (live : r.Live mem max) (narrow : max < 2^32)
    {h kind : UInt8} {rest : List UInt8} (wire : r.unread mem = h::kind::rest)
    (pol : h.toNat / 16 = 11) (old : stack (route kind)) :
    ReleaseExecHeader.observe e call d definition loops ords ifs mem r s = none := by
  rw [ReleaseExecHeader.observe_eq _ _ _ _ _ _ _ _ _ _ live narrow,wire]
  cases paid : e.debit 1 s <;>
    simp [frame d definition loops h kind rest pol old,ReleaseReplay.enter,paid]

theorem direct (fromC : Bool) (host : ReleaseMachine.Host) (ords : List Nat)
    (kind : UInt8) (dst : Nat) (old : stack (route kind)) :
    ReleaseMachine.runArm fromC host ords kind dst (route kind) = failure := by
  cases a : route kind <;> rw [a] at old <;> first | rfl | contradiction

end RegScript.CSource.StackMarker
