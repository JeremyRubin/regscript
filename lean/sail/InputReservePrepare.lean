import InputReserveContinue

/-! Run the standalone reserve call inside the existing execution stack
  bounds. The wire span and workspace remain outside its scratch frame. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 180000

open Verifier

namespace Reservation

variable {env : Nat} {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t r u : Registers}
  {pc fuel f src len total cost base : Nat} {bs : List UInt8} {v : Option Nat}

open WalkBatch.Preflight

variable {p wire slots width : Nat}

theorem reserveUnits.bound (result : reserveUnits total bs = some cost) : cost ≤ 4000000 := by
  unfold reserveUnits at result
  cases term : RVReserve.amount (bs.map UInt8.toFin) with
  | none => rw [term] at result; contradiction
  | some declared =>
    rw [term] at result
    dsimp only [Option.bind] at result
    split at result
    · cases result; assumption
    contradiction

theorem layoutAccess
    (layout : Layout domain base env p wire slots width bs dataAddress rodata m)
    (top : base+464 < 2^64) :
    Access domain (base-160) wire bs.length := by
  have := layout.room
  have := layout.wireSafe
  unfold OutsideInput at this
  exact ⟨by omega, fun k lo hi => layout.stack k (by omega) (by omega),
    layout.mapped, by omega⟩

theorem prepare
    (hit : Link.AtPC text domain s fuel 48 w (reserveRAM m base total))
    (fixed : Fixed base (standaloneArgs r) w)
    (args : ReserveCall w (reserveRAM m base total) base inputBase total wire bs.length)
    (stack : Stack domain base (standaloneArgs r) pc (reserveRAM m base total))
    (bounds : DirectBounds domain base pc r)
    (layout : Layout domain base env p wire slots width bs dataAddress rodata m)
    (fields : SetupFields m base p wire len bs.length)
    (small : total ≤ 4000000) (within : bs.length ≤ total) :
    match reserveUnits total bs with
    | none => Rejected domain s r m base pc
    | some n => Prepared domain s r m base pc p wire len bs.length n := by
  have room := layout.room
  have top : base+464 < 2^64 := by rw [stack.top]; exact stack.room
  have live := layout.keep (a := reserveRAM m base total) (fun k away => reserveRAM.keep (by omega))
  have result := run hit args top stack.mapped (fixed.fits bounds.fits hit)
    (show base-160+160 = base by omega) (layoutAccess live top)
    small within live.nonnull (Nat.le_of_lt live.endPtr) live.byte
  cases choice : reserveUnits total bs with
  | none =>
    rw [choice] at result
    exact (result.denied stack fixed).keep (fun _ away => reserveRAM.keep (by omega))
  | some cost =>
    rw [choice] at result
    have size : readLE m 8 (base+440) = bs.length :=
      (read_same _ _ (fun k lo hi => (reserveRAM.keep (by omega)).symm)).trans args.length
    exact result.paid stack fixed fields size (by omega) (reserveUnits.bound choice)

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
