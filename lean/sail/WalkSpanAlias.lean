import WalkSpanIndex
import WalkSpanRanges

/-! Copy the length and pointer from the preceding resolved span.
  A zero width requires a prior span. The copy does not consume
  another byte of the program. -/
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

def aliasRegs (op : Alu) (w : Registers) (n p : Nat) :=
  put (put (previousRow op w) 11 n) 10 p

private theorem aliasIndex (op : Alu) (index : SpanIndex v r w i n) (len ptr : Nat) :
    SpanIndex v r (aliasRegs op w len ptr) i n := by
  unfold aliasRegs previousRow
  iterate 5 refine SpanIndex.set ?_ _ _ rfl
  exact index

def copySpan (m : RAM) (v : Registers) (i origin : Nat) (span : Span) :=
  storeLE (storeLE m 8 (row v i+8) span.size) 8 (row v i) (origin+span.start)

theorem BodySpans.copy (code : BodySpans (loadLinked text 0) site take) (image : Link.Image text)
    (args : TableArgs domain v r) (hit : Link.AtPC text domain s fuel (site-61) w m)
    (index : SpanIndex v r w (i+1) n) (small : i+1 < 255)
    (map : Mapped domain 10088 (v 2)) (old : HasSpan v m origin i span) :
    ∃ t a, Link.AtPC text domain s (fuel+7) (site-54) t a ∧ SpanIndex v r t (i+1) n ∧
      HasSpan v a origin (i+1) span ∧
      ∀ k, k < row v (i+1) ∨ row v (i+1)+16 ≤ k → a k = m k := by
  let a := copySpan m v (i+1) origin span
  let t := aliasRegs rv w span.size (origin+span.start)
  have := args.stack.room
  have := args.state
  have fits : row v i+48 < 2^64 := by unfold row; omega
  have ptr : readLE (storeLE m 8 (row v (i+1)+8) span.size) 8 (row v i) = origin+span.start := by
    rw [read_disjoint _ _ _ _ _ _ (by rw [row_succ]; omega)]
    exact old.pointer
  have step : Link.AtPC text domain s (fuel+7) (site-54) t a := by
    apply hit.then_segment image (by decide)
    rw [code.inheritBody]
    dsimp only
    have last : row v (i+1)+16 < 2^64 := by rw [row_succ]; omega
    rw [index.readerSlot args (by omega), index.slot,
      show rv.plus (row v i) 8 = row v i+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (row v (i+1)) 8 = row v (i+1)+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (row v i) 0 = row v i from Nat.mod_eq_of_lt (by omega),
      show rv.plus (row v (i+1)) 0 = row v (i+1) from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load ?_ old.size (Link.Reaches.store rfl
      (Link.Reaches.load ?_ ptr (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))))
    all_goals
      intro k lo hi
      unfold row at lo hi
      exact map k (by omega) (by omega)
  have data : origin+span.start < 2^64 := old.pointer ▸ read_fits m 8 _
  have size : span.size < 2^64 := old.size ▸ read_fits m 8 _
  refine ⟨t, a, step, aliasIndex rv index _ _, ⟨read_store _ _ _ _ data, ?_⟩, ?_⟩
  · rw [show a = copySpan m v (i+1) origin span from rfl, copySpan,
      read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ size
  intro k outside
  unfold a copySpan
  iterate 2 rw [store_outside _ _ _ _ _ (by omega)]

theorem ProgramReader.alias (reader : ProgramReader v m origin pos len)
    (small : i < 255) (same : ∀ k, k < row v i ∨ row v i+16 ≤ k → a k = m k) :
    ProgramReader v a origin pos len := by
  refine ⟨(read_same _ _ ?_).trans reader.pointer, (read_same _ _ ?_).trans reader.size,
    (read_same _ _ ?_).trans reader.index, reader.valid⟩
  all_goals
    intro k lo hi
    unfold programReader at lo hi
    exact same k (by unfold row; omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
