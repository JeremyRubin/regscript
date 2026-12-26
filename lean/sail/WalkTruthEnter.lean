import WalkTruthExit

/-! Save the branch limits before invoking the source reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}
variable {ord : Option Nat} {value : Option (List UInt8)} {d : Nat}
variable {left right i j : Nat} {rest body : List UInt8}

structure Execution (text : List Nat) (start byte compact source : Nat) : Prop where
  reader : Reader text start byte compact
  truth : TruthCode (loadLinked text 0) start source
  select : SourceOp.Code (loadLinked text 0) source

def outcome (sel : UInt8) (ord : Option Nat) :=
  (SourceOp.immediateValue ord sel).bind (ReleaseControl.branchTruth sel)

structure Environment (domain : Nat → Prop) (v : Registers) (m : RAM) (ord : Option Nat) : Prop where
  room : v 10+352 ≤ 2^64
  inputs : ∀ {a}, Outside v a m → ∀ t : Registers, t 10 = v 10 → t 12 = base v+56 →
    SourceOp.Inputs domain t a ord

theorem Environment.keep (env : Environment domain v m ord) (same : Outside v a m) :
    Environment domain v a ord :=
  ⟨env.room, fun later => env.inputs (later.trans same)⟩

theorem Execution.enter (code : Execution text start byte compact source)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (apart : v 12+472 ≤ v 2-288 ∨ v 2 ≤ v 12)
    (small : n < 36) (fits : len < 2^32) (depth : readLE m 4 (v 12+460) = n)
    (env : Environment domain v m ord) (resolve : Resolve text domain v m source ord sel value)
    (hit : Link.AtPC text domain s fuel (start+479) w m)
    (live : Frame domain v pc w m) (rd : w 8 = v 12) (machine : w 9 = v 10)
    (slot : w 15 = v 12+12*n) (splitPC : w 11 = mid) (resume : w 13 = stop)
    (cond : readLE m 1 (base v+55) = sel.toNat) (cursor : readLE m 8 (v 12+16) = pos)
    (limit : readLE m 8 (v 12+8) = len) (range : mid ≤ stop) (within : stop ≤ len) :
    BranchReply text domain s v pc m n len pos mid stop
      (value.bind (ReleaseControl.branchTruth sel)) := by
  have image := code.reader.exit_.image
  obtain ⟨a, frame, same, fields, saved, current, next⟩ := code.truth.saveTarget image hit live
    h stack small fits range within rd slot splitPC resume cond cursor
  have test := code.truth.evaluate image code.select next frame h current fields machine
    env.room saved (env.inputs same) same resolve
  exact (test.exit code.reader code.truth h stack apart small fits within
    ((read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans limit)
    ((read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans depth)).before same

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
