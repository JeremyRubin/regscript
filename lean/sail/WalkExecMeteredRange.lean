import WalkExecRepeatVisits
import WalkExecBranchRun
import WalkExecRangeInputs
import WalkExecVerifyRun

/-! Compute an exact budget for reserved instructions, IF and
  REPEAT. Only the selected arm contributes to a visit. The work threshold includes a width charge at each loop
  header. Only actual instructions increment the dispatch count. -/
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
  {x : Prefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site}
variable {j left pos width parent value : Nat} {b : RAM} {t : Cpu}
  {next : List Saved} {outer : List Nat}
variable {origin : Nat}
variable {cost ticks rest more depth : Nat} {policy take : Nat}
  {p q : RAM → Work → UInt32 → Prop}

inductive MeteredRange (answers : Tests) : List Nat → Nat → List UInt8 → Nat → Nat → Prop where
  | nil {ids : List Nat} {depth : Nat} : MeteredRange answers ids depth [] 0 0
  | pair {ids : List Nat} {depth cost ticks : Nat} {op arg : UInt8} {bs : List UInt8} :
      IsReserved op → MeteredRange answers ids depth bs cost ticks →
      MeteredRange answers ids depth (op::arg::bs) (1+cost) (1+ticks)
  | verify {ids : List Nat} {depth cost ticks fee : Nat} {sel : UInt8} {bs : List UInt8} :
      answers.verify sel ids.head? = some fee → MeteredRange answers ids depth bs cost ticks →
      MeteredRange answers ids depth (0x52::sel::bs) ((1+fee)+cost) (1+ticks)
  | loop {ids : List Nat} {depth rest more : Nat} {bs : List UInt8} {x : Prefix}
      {fees dispatches : Nat → Nat} :
      ids.length < 4 → readLoop bs = some x → x.width.toNat ≠ 0 →
      (∀ i, i ≤ x.last.toNat →
        MeteredRange answers (i::ids) depth (x.rest.take x.width.toNat) (fees i) (dispatches i)) →
      MeteredRange answers ids depth (x.rest.drop x.width.toNat) rest more →
      MeteredRange answers ids depth (0x50::bs)
        ((VM.units x.width.toNat+1)+(visitTotal fees 0 (x.last.toNat+1)+rest))
        (1+(visitTotal dispatches 0 (x.last.toNat+1)+more))
  | branch {ids : List Nat} {depth cost ticks rest more : Nat} {sel : UInt8}
      {bs : List UInt8} {x : BranchPrefix} {yes : Bool} :
      depth < 32 → x.Read bs → answers.branch sel ids.head? = some yes →
      MeteredRange answers ids (depth+1) (x.arm yes) cost ticks →
      MeteredRange answers ids depth x.tail rest more →
      MeteredRange answers ids depth (0x53::sel::bs) (1+(cost+rest)) (1+(ticks+more))

theorem MeteredRange.execute {track : Prop} {answers : Tests}
    (ops : MeteredRange answers ids depth bs cost ticks)
    (before : AtRange text domain s v caller pc site start owner program count addr bytes cur fs frames ids m work calls)
    (code : ControlCode text bytes addr site start l policy take reader)
    (linked : BranchCode text bytes addr start reader)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (deep : ∀ f ∈ fs, f.depth < cur.depth)
    (level : ifs frames = depth) (head : cur.rest program = bs)
    (reads : RangeInputs text bytes addr policy domain v m track answers) (idle : track → Inactive v m ids) :
    ChargedRun text domain s v caller pc m site owner work calls cost ticks
      (WithInactive track v ids (AtRange text domain s v caller pc site start owner program count addr bytes
        {cur with pos := cur.len} fs frames ids)) := by
  induction ops generalizing m cur frames work calls with
  | nil =>
    have size := before.1.2.driver.unread
    rw [head, List.length_nil] at size
    have := before.1.2.driver.bounds.1
    have done : cur.len = cur.pos := by omega
    have eq : {cur with pos := cur.len} = cur :=
      congrArg (fun i => {cur with pos := i}) done
    rw [eq]
    exact ChargedRun.zero ⟨before, idle⟩
  | pair kind _ ih =>
    apply (before.reserved code entry space deep head kind idle).bind
    rintro a u c writes ⟨after, active⟩
    exact ih (cur := (cur.afterId program).afterId program) after deep level (Suspended.rest_after (Suspended.rest_after head))
      (reads.keep writes) active
  | @verify ids depth cost ticks fee sel bs paid _ tail =>
    obtain ⟨tracked, blocks, file, banks, operands, result⟩ := reads.verify paid
    have run := before.verify code blocks entry space deep head operands (idle tracked)
    rw [result] at run
    dsimp only at run
    apply run.bind
    rintro a u c writes ⟨after, kept⟩
    exact tail (cur := (cur.afterId program).afterId program) after deep level
      (Suspended.rest_after (Suspended.rest_after head))
      (reads.keep writes) (fun _ => kept)
  | @loop ids depth rest more bs x fees dispatches room parsed positive _ _ body tail =>
    obtain ⟨inside, suffix, valid⟩ := before.1.2.driver.repeatSlices head parsed
    apply (before.repeatStart code entry room head parsed positive).bind
    intro a u c paid entered
    have run := AtRange.visits (track := track) (ord := 0) (fees := fees) (dispatches := dispatches)
      (left := x.last.toNat) entered code entry deep positive valid (by simp)
      (fun {a work calls left ord} bound change active =>
        body ord.toNat bound active (fun f h => Nat.lt_succ_of_lt (deep f h))
          (by simpa [ifs, repeatFrame] using level) inside (reads.keep (change.trans paid))
          (fun _ => .cons _ _ _ _))
    apply run.bind
    rintro b w d writes ⟨after, kept⟩
    exact tail (cur := cur.repeatTail x) after deep level suffix (reads.keep (writes.trans paid)) kept
  | @branch ids depth cost ticks rest more sel bs x yes room read selected _ _ arm tail =>
    obtain ⟨inside, suffix, valid⟩ := before.1.2.driver.branchSlices (yes := yes) head read
    apply (before.branchStart code linked entry
      (fun f h => Nat.le_of_lt (deep f h)) (by omega) head read reads.branch selected idle).bind
    rintro a u c paid ⟨entered, active⟩
    have branches : ifs (branchFrame cur x::frames) = depth+1 := by
      simpa [ifs, branchFrame, Conditional.continuation] using level
    apply (arm entered (fun f h => Nat.lt_succ_of_lt (deep f h)) branches inside
      (reads.keep paid) active).bind
    rintro b w d writes ⟨after, kept⟩
    obtain ⟨z, change, next, preserve⟩ :=
      AtRange.branchEnd (cur := cur) (x := x) (yes := yes) after code entry deep valid
    exact (tail (cur := cur.branchTail x) next deep level suffix
      (reads.keep (change.range.trans (writes.trans paid))) (fun h => preserve (kept h))).prepend change

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
