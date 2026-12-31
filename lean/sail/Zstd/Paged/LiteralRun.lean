import Zstd.Paged.LiteralLoopVisit

/-! A fragment always consumes at least one byte or rejects. The
    induction follows the remaining literal count. It keeps every
    delivery that was visible before a later fragment rejected. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}


open Literal

variable {I : Invariant} {failed : Failure} {pages : List Delivery}

def Literal.Result (domain : Nat → Prop) (o : Output) (w : Registers) (m : RAM) (pc stop : Nat)
    (I : Invariant) (failed : Failure) (s : Cpu) (events : List Delivery) :=
  ∃ k v z, Preserved w v ∧ Link.AtPC text domain s k pc v z ∧ Literal.Outside w o m z ∧
    (v 10 = 1 ∧ I stop 0 z events ∨ v 10 = 0 ∧ failed z events)

private theorem loop (plan : Strategy domain o w I failed) (space : Region domain w o)
    (link : w 1 = address pc) (hit : Link.AtPC text domain s fuel (ZstdPC.emit+41) t a)
    (r : Regs w t left) (saved : Spills w m a) (prev : Literal.Outside w o m a)
    (state : I pos left a pages)
    (size : pos+left ≤ o.size) (live : 0 < left) :
    ThroughPages domain o.visit o.arg
      (fun back events => Result domain o w m pc (pos+left) I failed back (pages ++ events)) s := by
  induction left using Nat.strongRecOn generalizing s t fuel a pos pages with
  | ind left ih =>
    apply (plan.visit space hit r saved prev state size live).bind
    rintro back events ⟨v,z,regs,spills,kept,next⟩
    rcases next with ⟨count,fresh,resume⟩ | ⟨bad,j,reject⟩
    · let n := min left (2048-pos%2048)
      have piece := Piece.of_min size live
      have := space.layout.limit
      obtain ⟨k,u,after,path⟩ := countdown resume regs count (by omega) piece.fits
      have stop : pos+n+(left-n) = pos+left := by omega
      by_cases zero : left-n = 0
      · change Link.AtPC text domain back k (if left-n = 0 then ZstdPC.emit+376 else ZstdPC.emit+41) u z at path
        rw [if_pos zero] at path
        obtain ⟨j,x,keep,value,endPC⟩ := leave (ok := true) path space.stack link after spills
        apply ThroughPages.done
        refine ⟨j,x,z,keep,endPC,kept,.inl ⟨value,?_⟩⟩
        rw [List.append_nil,show pos+left = pos+n by omega,← zero]
        exact fresh
      change Link.AtPC text domain back k (if left-n = 0 then ZstdPC.emit+376 else ZstdPC.emit+41) u z at path
      rw [if_neg zero] at path
      have rest := ih (left-n) (by omega) path after spills kept fresh (by omega) (by omega)
      apply rest.map
      intro final tail finalState
      rw [List.append_assoc,stop] at finalState
      exact finalState
    obtain ⟨k,x,keep,value,endPC⟩ := leave (ok := false) reject space.stack link regs spills
    apply ThroughPages.done
    rw [List.append_nil]
    exact ⟨k,x,z,keep,endPC,kept,.inr ⟨value,bad⟩⟩

theorem literalRun (hit : Link.AtPC text domain s fuel ZstdPC.emit w m)
    (space : Region domain w o) (link : w 1 = address pc) (size : pos+w 13 ≤ o.size)
    (plan : Strategy domain o w I failed) (initial : I pos (w 13) (Emit.saved w m) []) :
    ThroughPages domain o.visit o.arg (Result domain o w m pc (pos+w 13) I failed) s := by
  by_cases zero : w 13 = 0
  · obtain ⟨v,keep,value,path⟩ := Emit.empty hit space.stack link zero
    apply ThroughPages.done
    refine ⟨_,v,_,keep,path,Literal.Outside.saved space m,.inl ⟨value,?_⟩⟩
    rw [zero] at initial ⊢
    exact initial
  obtain ⟨u,regs,entered⟩ := Literal.entry hit space.stack space.layout (plan.ready initial).1
    space.ptr space.paged zero
  exact loop plan space link entered regs (m := m) (fun _ _ _ => rfl)
    (Literal.Outside.saved space m) initial size (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
