import WalkDirectoryData
import WalkDirectoryEarly

/-! Instantiate the preflight theorem with a single input image. No
  assumptions about the contents of future scanner states are needed. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}
variable {program : List UInt8} {cost size key value : Nat}

theorem Loaded.table (data : Loaded domain v m program origin addr bytes dir) (args : TableArgs domain v r)
    (facts : NanoBase.DirectorySpans.Facts dir program.length) (ranges : Slices program dir) :
    TableInput domain v (installed v m) dir.routines.length origin addr bytes (poolBase v) dir := by
  refine ⟨facts.routines, fun a same => data.countAt args same, ?_⟩
  intro a same i b found
  exact ⟨data.rowAt args same facts.routines found,
    (data.sourceAt same facts.routines).slice data.endPtr (ranges.routine i b found),
    data.contents args same facts (by intro pos eq; cases eq; rfl)⟩

theorem Loaded.main (data : Loaded domain v m program origin addr bytes dir) (args : TableArgs domain v r)
    (facts : NanoBase.DirectorySpans.Facts dir program.length) (ranges : Slices program dir) :
    MainInput domain v (installed v m) dir.routines.length (origin+dir.starts.1)
      addr bytes (poolBase v) dir := by
  obtain ⟨ptr, len⟩ := data.mainSpan args
  refine ⟨ptr, len, ?_⟩
  intro a same
  exact ⟨(data.sourceAt same facts.routines).slice data.endPtr ranges.main,
    data.contents args same facts (by intro pos eq; contradiction)⟩

theorem Loaded.preflight (data : Loaded domain v m program origin addr bytes dir) (args : TableArgs domain v r)
    (loop : DirectoryLoop (loadLinked text 0) site)
    (routines : RoutineCode (loadLinked text 0) site start)
    (main : Main (loadLinked text 0) (site+33) start)
    (scanner : Code text bytes addr start)
    (hit : Link.AtPC text domain s fuel (site-31) r m)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    Scanned text domain s v r m site dir.routines.length dir := by
  have facts := NanoBase.DirectorySpans.facts parsed
  have ranges := slices parsed
  exact loop.preflight routines main scanner hit args (data.table args facts ranges)
    (data.main args facts ranges) parsed (by simp [facts.starts])

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
