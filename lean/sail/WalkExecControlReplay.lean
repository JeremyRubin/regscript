import WalkExecSpecialReplay

/-! Isolate the control header from replay of its borrowed bodies.
  IF takes one arm and advances over both. REPEAT reads the same body
  for each ordinal, preserving the enclosing ordinals in the suffix. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {σ : Type} {e : ReleaseControl.Effects σ} {call : ReleaseControl.Invoke σ}
  {dir : ReleaseControl.Directory} {definition : Option Nat} {d : ReleaseControl.Depth}
  {b cond last : UInt8} {tail rest yes no body : Bytes} {fuel pos ifs n : Nat}
  {ids : List Nat} {st : σ}

def branchAction (e : ReleaseControl.Effects σ) (ids : List Nat) (cond : UInt8) (st : σ) :
    Option (Bool × σ) := do
  let charged := e.dispatch (← e.debit 1 st)
  let (value, next) ← e.source ids cond charged
  return (← ReleaseControl.branchTruth cond value, next)

def loopAction (e : ReleaseControl.Effects σ) (body : Bytes) (st : σ) : Option σ := do
  let charged := e.dispatch (← e.debit 1 st)
  guard (body.length > 0)
  e.debit ((body.length+7)/8) charged

theorem branchRange
    (read : Extensions.reader dir definition d.loops b tail =
      some (.ordinary (.branch cond n yes no rest))) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st Extensions.reader =
      (branchAction e ids cond st).bind fun (truth, u) =>
        (if truth then
          ReleaseReplay.range dir definition e call fuel (pos+n)
            {d with branches := d.branches+1} yes ids (ifs+1) u Extensions.reader
        else
          ReleaseReplay.range dir definition e call fuel (pos+n+yes.length)
            {d with branches := d.branches+1} no ids (ifs+1) u Extensions.reader).bind
          (fun state => ReleaseReplay.range dir definition e call fuel (pos+n+yes.length+no.length) d rest ids ifs state Extensions.reader) := by
  rw [ReleaseReplay.range, read]
  simp only [ReleaseReplay.enter, branchAction, bind, pure, Option.bind_assoc, Option.bind_some,
    apply_ite (fun result : Option σ => result.bind
      (fun state => ReleaseReplay.range dir definition e call fuel (pos+n+yes.length+no.length) d rest ids ifs state Extensions.reader))]

theorem loopRange
    (read : Extensions.reader dir definition d.loops b tail =
      some (.ordinary (.loop last body rest))) :
    ReleaseReplay.range dir definition e call (fuel+1) pos d (b::tail) ids ifs st Extensions.reader =
      (loopAction e body st).bind fun u =>
        ((List.range (last.toNat+1)).foldlM (fun state i =>
          ReleaseReplay.range dir definition e call fuel (pos+3)
            {d with loops := d.loops+1} body (i::ids) ifs state Extensions.reader) u).bind
          (fun state => ReleaseReplay.range dir definition e call fuel (pos+3+body.length) d rest ids ifs state Extensions.reader) := by
  rw [ReleaseReplay.range, read]
  simp only [ReleaseReplay.enter, loopAction, bind, pure, Option.bind_assoc, Option.bind_some]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
