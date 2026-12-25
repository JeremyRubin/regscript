import WalkExecCharged

/-! Derive call metadata from the actual directory scan. The
  routine rows and the table pointer are separate from the ages
  and allocation pointers filled in during arena setup. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {cur f : Suspended} {fs : List Suspended} {l : Site}
  {b arity : UInt8} {live peak : RoutineDepth.Frames}
  {first len backPC : Nat} {calls : UInt32}
variable {cost : Nat} {defs : List ReleaseControl.Routine}
  {defn : ReleaseControl.Routine} {wire : List UInt8}

def TableIntact (v : Registers) (a m : RAM) :=
  ∀ k, (v 2+24 ≤ k ∧ k < v 2+8184 ∨ v 2+9760 ≤ k ∧ k < v 2+9768) → a k = m k

theorem TableIntact.trans (later : TableIntact v z a) (early : TableIntact v a m) :
    TableIntact v z m := fun k h => (later k h).trans (early k h)

theorem TableIntact.clear (space : ArenaSpace domain v workspace slots width) :
    TableIntact v (clearLengths m workspace) m := by
  have := space.safe.1
  have := space.headerSize
  exact fun k h => if_neg (by omega)

theorem TableIntact.allocate {zero : Bool} {contents : RAM} (fresh : OutsideDeque v p size) :
    TableIntact v (allocationRAM m zero p size contents) m := by
  have := fresh.1
  exact fun k h => allocationRAM.outside (by omega)

theorem TableIntact.initialize (space : ArenaSpace domain v workspace slots width) (small : count ≤ 255) :
    TableIntact v (firstRAM v m workspace count storage p n) m := by
  have := space.safe.1
  have := space.headerSize
  intro k h
  unfold firstRAM
  rw [execRAM.keep (by omega) (by omega)]
  exact storageRAM.keep (by omega) (by omega) (by omega)

theorem TableIntact.rowBytes (same : TableIntact v a m) (inside : b.toNat < 255) (k : Nat)
    (low : row v b.toNat ≤ k) (high : k < row v b.toNat+32) : a k = m k := by
  unfold row at low high
  exact same k (.inl (by omega))

theorem RuntimeDirectory.routine
    (data : RuntimeDirectory domain v m program origin addr bytes dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (recorded : Recorded v 0 m defs)
    (intact : TableIntact v a m)
    (inputs : (ReleaseControl.arities dir)[b.toNat]? = some arity)
    (body : (dir.starts.2.zip dir.routines)[b.toNat]? = some (first,wire))
    (summary : defs[b.toNat]? = some defn) :
    Selection v a b arity ∧
      Callee v a origin program dir.routines.length b.toNat first wire.length defn.peak := by
  have := (NanoBase.DirectorySpans.facts parsed).routines
  have bound := (List.getElem?_eq_some_iff.mp body).choose
  rw [List.length_zip] at bound
  have saved := intact.rowBytes (b := b) (by omega)
  have peaks := recorded _ _ summary
  rw [Nat.zero_add] at peaks
  obtain ⟨pointer, length⟩ := data.span _ _ body
  exact ⟨⟨(read_same _ _ (fun k lo hi => intact k (.inr (by omega)))).trans data.table,
    (read_same _ _ (fun k lo hi => saved k (by omega) (by omega))).trans (data.arity _ _ inputs)⟩,
    by omega,
    ⟨(read_same _ _ (fun k lo hi => saved k (by omega) (by omega))).trans peaks.repeatCount,
      (read_same _ _ (fun k lo hi => saved k (by omega) (by omega))).trans peaks.branchCount,
      peaks.small, peaks.narrow⟩,
    (read_same _ _ (fun k lo hi => saved k (by omega) (by omega))).trans pointer,
    (read_same _ _ (fun k lo hi => saved k (by omega) (by omega))).trans length,
    ((slices parsed).routine _ _ body).inside⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
