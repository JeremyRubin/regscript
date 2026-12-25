import WalkSpanCode
import WalkSpanFields

/-! Subtract the reader cursor from the authenticated length and borrow
  the remaining bytes into the main slot before descriptor scanning. -/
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
variable {take pos len dest back : Nat}

def mainEntry (site : Nat) (w : Registers) (pos : Nat) :=
  put (mainSpanArgs rv w pos) 1 (address (site-32))

private theorem mainArgs (op : Alu) (r : Registers) (pos link : Nat) :
    let t := put (mainSpanArgs op r pos) 1 link
    Restores r t ∧ t 10 = op.plus (r 2) (readerOffset op) ∧
      t 11 = op.minus (r 9) pos ∧ t 12 = op.plus (r 2) 8 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro i ne quiet
  have free : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 := by simp [volatile] at quiet; omega
  simp only [mainSpanArgs, put, ne, free, ↓reduceIte]

theorem MainSpan.callReader (code : MainSpan (loadLinked text 0) site take)
    (image : Link.Image text) (args : TableArgs domain v r)
    (hit : Link.AtPC text domain s fuel (site-40) r m)
    (map : Mapped domain 10088 (v 2)) (reader : ProgramReader v m origin pos len) :
    Link.AtPC text domain s (fuel+8) take (mainEntry site r pos) m := by
  have := args.stack.room
  have := args.state
  have := code.room
  apply hit.then_segment image (by decide)
  rw [code.setup, args.baseAddress,
    show rv.plus (v 2+9728) 352 = v 2+10080 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => map k (by omega) (by omega)) reader.index ?_
  rw [Replay.direct_call code.call, show site-34+2 = site-32 by omega]
  exact Link.Reaches.tail _ _ _ _

theorem MainSpan.finish (code : MainSpan (loadLinked text 0) site take)
    (leaf : Link.Leaf text take rsTakeBytes) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site-40) r m) (args : TableArgs domain v r)
    (fields : Resolved domain v m program origin addr bytes dir)
    (reader : ProgramReader v m origin dir.starts.1 program.length)
    (lenReg : r 9 = program.length) (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    ∃ t a, Link.AtPC text domain s (fuel+8+18+1) (site-31) t a ∧ Restores r t ∧
      Loaded domain v a program origin addr bytes dir ∧ SpanChanges v (v 2+8) a m := by
  have call := code.callReader image args hit fields.stack reader
  have := args.stack.room
  have := args.state
  have total := (slices parsed).last
  have := fields.source.bound
  obtain ⟨preserved, rd, n, out⟩ := mainArgs rv r dir.starts.1 (address (site-32))
  have offset : readerOffset rv = 10064 := by decide
  have pointer : rv.plus (r 2) (readerOffset rv) = programReader v := by
    rw [offset, args.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have remaining : rv.minus (r 9) dir.starts.1 = dir.main.length := by
    rw [lenReg]
    change (program.length+2^64-dir.starts.1) % 2^64 = _
    omega
  have destEq : rv.plus (r 2) 8 = v 2+8 := by
    rw [args.sp]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t, a, backAt, abi, one, done⟩ :=
    reader.borrow leaf call (back := site-32) rfl (rd.trans pointer) (n.trans remaining)
      (out.trans destEq) fields.stack (by omega) fields.source.nonnull fields.endPtr
      (by omega) (by unfold programReader; omega) (by omega)
  have branch := code.check t
  rw [if_neg (show t 10 ≠ 0 by omega)] at branch
  exact ⟨_, _, backAt.then_tail image (by decide) branch,
    fun i ne quiet => (abi i quiet).trans (preserved i ne quiet),
    fields.load done (NanoBase.DirectorySpans.facts parsed), done.outside⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
