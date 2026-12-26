import RegScript.CSource.ExecRange.Dispatch

namespace RegScript.CSource.StackMarker
open ReleaseControl (Directory Depth Instr Parsed Effects Invoke)
open ReleaseRoute (Arm route)

/-- Unassigned policy bytes terminate scanning before dispatch. -/
theorem frame (d : Directory) (definition : Option Nat) (loops : Nat) (h kind : UInt8)
    (rest : List UInt8) (pol : h.toNat / 16 = 11) (reserved : ReleaseControl.policyMarker kind.toNat) :
    ReleaseControl.frame d definition loops h (kind :: rest) = some (.ordinary .success) := by
  have a : h ≠ 0x5c := by intro e; subst h; contradiction
  have b : h ≠ 0x5d := by intro e; subst h; contradiction
  have c : h ≠ 0x53 := by intro e; subst h; contradiction
  have restore : h ≠ 0x5e := by intro e; subst h; contradiction
  simp [ReleaseControl.frame,pol,reserved,a,b,c,restore]

/-- A marker ends either scan without reading the trailing bytes. -/
theorem scan (d : Directory) (definition : Option Nat) (fuel offset : Nat) (depth : Depth)
    (rev : List Instr) (h kind : UInt8) (rest : List UInt8)
    (pol : h.toNat / 16 = 11) (reserved : ReleaseControl.policyMarker kind.toNat) :
    ReleaseControl.scanRange d definition (fuel+1) offset depth (h::kind::rest) rev =
      Parsed.success := by
  rw [ReleaseControl.scanRange,frame d definition depth.loops h kind rest pol reserved]

/-- Even if invoked without preflight, the physical header cannot
dispatch a reserved policy byte, regardless of the supplied effects. -/
theorem no_dispatch (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Option Nat)
    (loops : Nat) (ords : List Nat) (ifs : Nat) (mem : List UInt8) (r : Reader) (s : σ)
    {max : Nat} (live : r.Live mem max) (narrow : max < 2^32)
    {h kind : UInt8} {rest : List UInt8} (wire : r.unread mem = h::kind::rest)
    (pol : h.toNat / 16 = 11) (reserved : ReleaseControl.policyMarker kind.toNat) :
    ReleaseExecHeader.observe e call d definition loops ords ifs mem r s = none := by
  rw [ReleaseExecHeader.observe_eq _ _ _ _ _ _ _ _ _ _ live narrow,wire]
  cases paid : e.debit 1 s <;>
    simp [frame d definition loops h kind rest pol reserved,ReleaseReplay.enter,paid]

end RegScript.CSource.StackMarker
