import InputReserveEntry

/-! Run the authenticated standalone call through reservation and the
  entry debit. A bad header, an excessive declaration or a short budget
  returns false with all memory outside the two frames preserved. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost base : Nat} {bs : List UInt8} {v : Option Nat}

variable {wire slots width stream : Nat} {xs : List UInt8}

def budget (total : Nat) (bs : List UInt8) : Option UInt32 :=
  (reserveUnits total bs).map fun n => (4*n).toUInt32

theorem authenticated
    (ret : AuthReturn domain base inputBase (standaloneArgs r) m wire true s t)
    (stack : Stack domain base (standaloneArgs r) pc m)
    (saved : SavedArgs m base w wire bs.length) (pool : w 15 = 0) (output : w 16 = r 14)
    (bounds : DirectBounds domain base pc r)
    (layout : Layout domain base (w 11) (w 10) wire slots width bs dataAddress rodata m)
    (input : StreamSource domain base m (w 12) stream xs)
    (safe : xs.length ≠ 0 → OutsideInput base stream xs.length)
    (small : w 29 ≤ 4000000) (within : bs.length ≤ w 29) :
    Link.ThroughFills text domain (fun back =>
      match budget (w 29) bs with
      | none => Rejected domain back r m base pc
      | some ticks =>
        Entered domain back r m base pc (w 10) wire slots width stream (w 11) xs bs ticks) s := by
  apply (ret.reserve stack saved pool input.first input.apart).map
  rintro back ⟨u, hit, fixed, args, caller, fields⟩
  have result := prepare hit fixed args caller bounds (layout.keep setupRAM.keep.frame)
    fields small within
  unfold budget
  cases choice : reserveUnits (w 29) bs with
  | none =>
    rw [choice] at result
    exact result.keep setupRAM.keep.frame
  | some cost =>
    rw [choice] at result
    exact result.enter rfl fields stack bounds layout input safe saved.verifier
      (saved.output.trans output)

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
