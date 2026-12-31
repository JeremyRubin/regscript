import Zstd.Paged.LiteralLoopSource
import Zstd.Paged.LiteralDestination
import Zstd.Paged.Advance
import Zstd.Paged.AdvanceVerifier

/-! One linked pass through the page loop. The write can invoke a
    memory routine. Only the subsequent advance can invoke a visitor. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}


abbrev Invariant := Nat → Nat → RAM → List Delivery → Prop
abbrev Failure := RAM → List Delivery → Prop

structure Strategy (domain : Nat → Prop) (o : Output) (w : Registers)
    (I : Invariant) (failed : Failure) : Prop where
  ready : ∀ {pos left a pages}, I pos left a pages → o.Stored a ∧ o.At a pos
  source : ∀ {pos left a pages n u}, I pos left a pages → Piece o pos left n →
    Regs w u left → u 11+u 10 = o.address pos → u 20 = n →
    Source domain u (o.install a pos)
      (fun z => Written w o a z pos n → I (pos+n) (left-n) (o.after z pos n)
        (pages ++ deliveries o z pos n)) (fun z => failed z pages)

variable {I : Invariant} {failed : Failure} {pages : List Delivery}

def Visited (domain : Nat → Prop) (o : Output) (w : Registers) (m : RAM) (pos left n : Nat)
    (I : Invariant) (failed : Failure) (pages : List Delivery) (s : Cpu) (events : List Delivery) :=
  ∃ v z, Regs w v left ∧ Spills w m z ∧ Outside w o m z ∧
    (v 20 = n ∧ I (pos+n) (left-n) z (pages ++ events) ∧ Resume domain s (ZstdPC.emit+39) v z ∨
     failed z (pages ++ events) ∧ ∃ k, Link.AtPC text domain s k (ZstdPC.emit+347) v z)

theorem Strategy.visit (plan : Strategy domain o w I failed) (space : Region domain w o)
    (hit : Link.AtPC text domain s fuel (ZstdPC.emit+41) t a)
    (r : Regs w t left) (saved : Spills w m a) (prev : Outside w o m a)
    (state : I pos left a pages)
    (size : pos+left ≤ o.size) (live : 0 < left) :
    ThroughPages domain o.visit o.arg
      (Visited domain o w m pos left (min left (2048-pos%2048)) I failed pages) s := by
  have := space.layout.limit
  have piece := Piece.of_min size live
  obtain ⟨st,cur⟩ := plan.ready state
  obtain ⟨k,u,keep,count,page,off,path⟩ := literalDestination hit space.layout st cur
    (by omega) (r.output.trans space.ptr) (by rw [r.count]; omega) r.three r.page
  rw [r.count] at count
  have first := r.update (fun i _ _ ne q => keep i ne q) ((keep 8 (by decide) rfl).trans r.count)
  have addr : u 11+u 10 = o.address pos := by rw [page,off]; rfl
  have input := plan.source state piece first addr count
  apply ThroughPages.memory (input.run path first addr count piece.live)
  rintro back ⟨j,v,z,same,write,outcome⟩
  have regs := first.keep same
  have spills := write.spills space piece saved
  have kept := prev.write write piece
  rcases outcome with ⟨next,finish⟩ | ⟨bad,fail⟩
  · have fr := write.fragment space piece st cur
    have length := (same 20 (by decide) rfl).trans count
    have advance := zstd_literal_advance.step (.inr ⟨j,finish⟩) fr (regs.output.trans space.ptr)
      length (by decide)
    apply advance.map
    rintro done events ⟨rfl,v',held,endPC⟩
    exact ⟨v',_,regs.keep held,spills.advance space _ _,kept.advance _ _,
      .inl ⟨(held 20 (by decide) rfl).trans length,next write,endPC⟩⟩
  apply ThroughPages.done
  exact ⟨v,z,regs,spills,kept,.inr ⟨by rw [List.append_nil]; exact bad,j,fail⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
