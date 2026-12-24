import WalkTruthFetch

/-! Finish enter_branch through its saved link and the walk_step
  epilogue. Only a successful result pushes the control depth. -/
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

theorem Reader.rejectCondition (r : Reader text start byte compact)
    (hit : Link.AtPC text domain s fuel (start+602) w a)
    (live : Nested layout domain v pc u m w a) (h : Caller domain v pc p len)
    (back : u 1 = address (start+264)) :
    Invalid text domain s v pc a := by
  have fail := hit.then_tail r.exit_.image (by decide) (r.enter.fail rv w)
  obtain ⟨_, t, _, frame, zero, ret⟩ :=
    (live.write 10 _ (by decide)).finish h r.exit_.image r.enter.pop fail back
  change t 10 = 0 at zero
  have test := r.entry.test t
  rw [if_pos zero] at test
  have reject := r.exit_.packed (ret.then_tail r.exit_.image (by decide) test) frame
  rw [zero] at reject
  exact reject

theorem Evaluated.exit
    (result : Evaluated text domain s v pc u m start n pos mid stop answer)
    (r : Reader text start byte compact) (code : TruthCode (loadLinked text 0) start source)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (back : u 1 = address (start+264)) (saved : u 8 = v 12)
    (limit : readLE m 8 (v 12+8) = len) (depth : readLE m 4 (v 12+460) = n) :
    BranchReply text domain s v pc m n len pos mid stop answer := by
  obtain ⟨a, w, live, cursor, fields, decision⟩ := result
  refine ⟨a, live.same, cursor, ?_⟩
  cases answer with
  | none =>
    obtain ⟨_, t, held, failed⟩ := decision
    exact r.rejectCondition failed (live.resume held.saved) h back
  | some yes =>
    have size : readLE a 8 (v 12+8) = len :=
      (read_same _ _ (fun k lo hi => live.same k (by omega) (by omega))).trans limit
    obtain ⟨_, _, written, ok, done⟩ := code.arm r.exit_.image decision live h apart
      (fields (by simp)) stack small fits within size
    obtain ⟨_, t, abi, frame, value, ret⟩ :=
      written.finish h r.exit_.image r.enter.pop done back
    have test := r.entry.test t
    rw [if_neg (by rw [value, ok]; decide)] at test
    have next := ret.then_tail r.exit_.image (by decide) test
    apply r.push h next frame stack ((abi 8 rfl).trans saved) small
    refine (read_same _ _ ?_).trans depth
    intro i lo hi
    exact (branchRAM.keep small (by omega)).trans (live.same i (by omega) (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
