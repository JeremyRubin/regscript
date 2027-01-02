import WalkTruthFetch

/-! Only a valid source and condition push the control depth. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}
variable {ord : Option Nat} {value : Option (List UInt8)} {d : Nat}
variable {answer : Option Bool}

def branchState (v : Registers) (n len mid stop : Nat) (yes : Bool) (a : RAM) :=
  deepen v n (branchRAM v n len mid stop yes a)

def BranchReply (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) (n len pos mid stop : Nat) (answer : Option Bool) :=
  ∃ a, Outside v a m ∧ readLE a 8 (v 12+16) = pos ∧ match answer with
    | none => Invalid text domain s v pc a
    | some yes => More text domain s v pc (branchState v n len mid stop yes a)

theorem BranchReply.before (run : BranchReply text domain s v pc a n len pos mid stop answer)
    (same : Outside v a m) : BranchReply text domain s v pc m n len pos mid stop answer := by
  obtain ⟨z, keep, cursor, result⟩ := run
  exact ⟨z, keep.trans same, cursor, result⟩

theorem Evaluated.exit
    (result : Evaluated text domain s v pc m start n pos mid stop answer)
    (r : Reader text start byte compact) (code : TruthCode (loadLinked text 0) start source)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (apart : v 12+472 ≤ v 2-4016 ∨ v 2 ≤ v 12)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (limit : readLE m 8 (v 12+8) = len) (depth : readLE m 4 (v 12+460) = n) :
    BranchReply text domain s v pc m n len pos mid stop answer := by
  obtain ⟨a, w, live, same, cursor, fields, decision⟩ := result
  refine ⟨a, same, cursor, ?_⟩
  cases answer with
  | none =>
    obtain ⟨_, t, held, failed⟩ := decision
    have frame := live.keep (t := t) (a := a) (fun i _ q => held i q) (fun _ _ _ => rfl)
    have back := failed.then_tail r.exit_.image (by decide) (r.prefix_.full rv t)
    exact r.exit_.packed back (frame.write 10 _ (by decide))
  | some yes =>
    exact code.arm r decision live h fields stack small fits within
      ((read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans limit)
      ((read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans depth)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
