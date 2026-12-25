import WalkSpanResolve

/-! The input to the span pass contains stored lengths. The physical
  pointers and the length of the main body follow from execution. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open NanoBase.DirectorySpans

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}
variable {program : List UInt8} {cost size key value : Nat}
variable {take pos len dest back : Nat}
variable {sizes : List Nat} {spans : List Span} {span last : Span} {prior : Option Span}
variable {plan : Plan}

structure AtBodies (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v r : Registers)
    (m : RAM) (site : Nat) (program : List UInt8) (origin addr : Nat) (bytes : List Nat)
    (plan : Plan) : Prop where
  args : TableArgs domain v r
  fields : LayoutFields domain v m program origin addr bytes (ReleaseLocations.directory program plan)
  hit : ∃ fuel, Link.AtPC text domain s fuel (bodyPC site plan) r m
  count : (widthsOf plan).length ≠ 0 → r 19 = (widthsOf plan).length
  len : r 9 = program.length
  reader : ProgramReader v m origin (bodyStart plan) program.length
  widths : Widths v m 0 (widthsOf plan)

def SpansScanned (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v r : Registers)
    (m : RAM) (site : Nat) (program : List UInt8) (origin addr : Nat) (bytes : List Nat)
    (dir : ReleaseControl.Directory) : Prop :=
  ∃ t a z, Steady r t ∧ TableArgs domain v t ∧ SpanWrites v 0 a m ∧
    SpanChanges v (v 2+8) z a ∧ Loaded domain v z program origin addr bytes dir ∧
    Scanned text domain s v t z site dir.routines.length dir

theorem TableArgs.after (args : TableArgs domain v r) (regs : Steady r t)
    (hit : Link.AtPC text domain s fuel site t m) : TableArgs domain v t := by
  obtain ⟨_, _, entry, _⟩ := hit
  exact ⟨regs.caller args entry, args.stack, regs.base args⟩

theorem AtBodies.preflight (input : AtBodies text domain s v r m site program origin addr bytes plan)
    (image : Link.Image text) (leaf : Link.Leaf text take rsTakeBytes)
    (bodies : BodySpans (loadLinked text 0) site take) (rest : MainSpan (loadLinked text 0) site take)
    (loop : DirectoryLoop (loadLinked text 0) site)
    (routines : RoutineCode (loadLinked text 0) site start)
    (main : Main (loadLinked text 0) (site+33) start)
    (scanner : Code text bytes addr start)
    (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    SpansScanned text domain s v r m site program origin addr bytes
      (ReleaseLocations.directory program plan) := by
  obtain ⟨_, hit⟩ := input.hit
  obtain ⟨_, _, _, done, saved, len, reader, data, change⟩ :=
    bodies.resolve image leaf input.args parsed input.fields hit input.count input.reader input.widths
  have success := planParse parsed
  obtain ⟨_, _, ready, kept, loaded, written⟩ :=
    rest.finish leaf image done (input.args.after saved done) data reader (len.trans input.len) success
  have args := input.args.after (saved.after kept) ready
  exact ⟨_, _, _, saved.after kept, args, change, written, loaded,
    loaded.preflight args loop routines main scanner ready success⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
