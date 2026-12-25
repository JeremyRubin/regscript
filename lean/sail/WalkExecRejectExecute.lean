import WalkExecRejectVisit

/-! Execute a rejected path from an arbitrary nested reader and
  matching source views. Every prefix can also run out of work. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid stop pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}
open ReleaseBatch
variable {policy take depth cost ticks : Nat} {file : Register → Bytes}
  {banks : List ReleaseMachine.Bank} {answers : Tests}

theorem RejectedRange.execute
    (ops : RejectedRange (Tests.sources file banks) ids depth bs)
    (before : AtRange text domain s v caller pc site start owner program count addr bytes
      cur fs frames ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (blocks : VerifyBlocks text bytes addr policy)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (level : ifs frames = depth) (head : cur.rest program = bs)
    (reads : OperandReads text domain v m file banks) (idle : Inactive v m ids) :
    FailedRange text domain s v caller pc m site owner := by
  induction ops generalizing m cur frames work calls with
  | invalid room read missing =>
    exact before.invalid code linked entry
      (fun f h => Nat.le_of_lt (deep f h)) (by omega) head read (reads.conditions entry) idle missing
  | @verifyFailed ids depth sel bs failed =>
    have run := before.verify code blocks entry space deep head reads idle
    change verifyCost (SourceOp.value file banks ids.head? sel) = none at failed
    rwa [failed] at run
  | @verifyTail ids depth fee sel bs paid _ tail =>
    have run := before.verify code blocks entry space deep head reads idle
    change verifyCost (SourceOp.value file banks ids.head? sel) = some fee at paid
    rw [paid] at run
    dsimp only at run
    apply run.reject
    rintro a u c writes ⟨after, kept⟩
    exact tail (cur := (cur.afterId program).afterId program) after deep level
      (Suspended.rest_after (Suspended.rest_after head)) (reads.keep writes) kept
  | pair kind _ ih =>
    apply (before.reserved (track := True) code entry space deep head kind (fun _ => idle)).reject
    rintro a u c writes ⟨after, active⟩
    exact ih after deep level (Suspended.rest_after (Suspended.rest_after head))
      (reads.keep writes) (active trivial)
  | @arm ids depth sel bs x yes room read selected _ arm =>
    obtain ⟨inside, _, _⟩ := before.1.2.driver.branchSlices (yes := yes) head read
    apply (before.branchStart (track := True) code linked entry
      (fun f h => Nat.le_of_lt (deep f h)) (by omega) head read
      (ExactReads.defined (reads.conditions entry)) selected (fun _ => idle)).reject
    rintro a u c paid ⟨entered, active⟩
    exact arm entered (fun f h => Nat.lt_succ_of_lt (deep f h))
      (by simpa [ifs, branchFrame, Conditional.continuation] using level)
      inside (reads.keep paid) (active trivial)
  | @branchTail ids depth cost ticks sel bs x yes room read selected arm _ tail =>
    obtain ⟨inside, suffix, valid⟩ := before.1.2.driver.branchSlices (yes := yes) head read
    apply (before.branchStart (track := True) code linked entry
      (fun f h => Nat.le_of_lt (deep f h)) (by omega) head read
      (ExactReads.defined (reads.conditions entry)) selected (fun _ => idle)).reject
    rintro a u c paid ⟨entered, active⟩
    apply (arm.execute entered code linked entry space (fun f h => Nat.lt_succ_of_lt (deep f h))
      (by simpa [ifs, branchFrame, Conditional.continuation] using level)
      inside (RangeInputs.sources entry blocks (reads.keep paid)) active).reject
    rintro b w d writes ⟨after, kept⟩
    obtain ⟨z, change, next, preserve⟩ :=
      AtRange.branchEnd (cur := cur) (x := x) (yes := yes) after code entry deep valid
    apply FailedRange.prepend change.range
    exact tail next deep level suffix (reads.keep (change.range.trans (writes.trans paid)))
      (preserve (kept trivial))
  | emptyLoop parsed empty =>
    have start := before.1.repeatStart code.headers code.enter code.driver code.finish
      entry before.2 head
    split at start
    · exact start
    rw [parsed] at start
    dsimp only at start
    rwa [if_pos (.inl empty)] at start
  | @visit ids depth bad bs x fees dispatches room parsed positive bound body _ stop =>
    obtain ⟨inside, _, _⟩ := before.1.2.driver.repeatSlices head parsed
    apply (before.repeatStart code entry room head parsed positive).reject
    intro a u c paid entered
    apply AtRange.rejectVisit (ord := 0) (skip := bad) (fees := fees) (dispatches := dispatches)
      entered code entry positive bound (by simp) bound
    · intro b w d left ord earlier change active
      exact (body ord.toNat earlier).execute (track := True) active code linked entry space
        (fun f h => Nat.lt_succ_of_lt (deep f h)) (by simpa [ifs, repeatFrame] using level)
        inside (RangeInputs.sources entry blocks (reads.keep (change.trans paid))) (fun _ => .cons _ _ _ _)
    intro b w d left change active
    exact stop active (fun f h => Nat.lt_succ_of_lt (deep f h))
      (by simpa [ifs, repeatFrame] using level) inside (reads.keep (change.trans paid))
      (.cons _ _ _ _)
  | @loopTail ids depth bs x fees dispatches room parsed positive body _ tail =>
    obtain ⟨inside, suffix, valid⟩ := before.1.2.driver.repeatSlices head parsed
    apply (before.repeatStart code entry room head parsed positive).reject
    intro a u c paid entered
    have run := AtRange.visits (track := True) (ord := 0) (fees := fees) (dispatches := dispatches)
      (left := x.last.toNat) entered code entry deep positive valid (by simp)
      (fun {a work calls left ord} bound change active =>
        (body ord.toNat bound).execute active code linked entry space
          (fun f h => Nat.lt_succ_of_lt (deep f h))
          (by simpa [ifs, repeatFrame] using level) inside (RangeInputs.sources entry blocks (reads.keep (change.trans paid)))
          (fun _ => .cons _ _ _ _))
    apply run.reject
    rintro b w d writes ⟨after, kept⟩
    exact tail after deep level suffix (reads.keep (writes.trans paid)) (kept trivial)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
