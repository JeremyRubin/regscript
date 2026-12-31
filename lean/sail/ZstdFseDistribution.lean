import ZstdFseTrace

/-! Termination and both exits of the linked distribution loop. Charge
    each successful iteration to the symbols it advances. Only the final
    failed read or skip can spend fuel without advancing the count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

inductive Aborted (domain : Nat → Prop) (w : Registers) (m : RAM) : Registers → RAM → Prop where
  | read {t a} (h : LoopState domain w m t a (t 13)) (live : 0 < t 19)
      (fault : ReadFault t a) : Aborted domain w m t a
  | skip {t a r u} (live : 0 < t 19) (f : Frequency t a r u)
      (state : LoopState domain w m u a (u 13)) (bounds : StoreBounds u)
      (fault : StoreFault u a) : Aborted domain w m t a
  | step {t a r u v} (head : Iteration domain w m t a r u v)
      (tail : Aborted domain w m v (storedFrequency u a)) : Aborted domain w m t a

def Failed (w : Registers) (m : RAM) (off : Nat) (u : Registers) (a : RAM) :=
  (off = 20 ∨ off = 21 ∧ u 11 = 0) ∧ Fixed w u ∧
    ∀ i, i < sp w+14 ∨ sp w+120 ≤ i → a i = initRAM w m i

def Complete (domain : Nat → Prop) (w : Registers) (m : RAM) (t : Registers) (a : RAM)
    (off : Nat) (u : Registers) (b : RAM) :=
  off = 183 ∧ u 19 = 0 ∧ LoopState domain w m u b (u 13) ∧
    ∃ fields, Parsed domain w m u b t a fields

variable {domain : Nat → Prop} {s : Cpu} {w t u : Registers} {m a : RAM} {fuel : Nat}

theorem LoopState.distribution (h : LoopState domain w m t a (t 13))
    (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+68) t a) (live : 0 < t 19)
    (k : Nat) (room : 53 < t 13+k) :
    ∃ n off z b, n ≤ 117 * (53 - t 13) + 1018 ∧
      Link.AtPC text domain s (fuel+n) (ZstdPC.readFse+off) z b ∧
      ((Failed w m off z b ∧ Aborted domain w m t a) ∨ Complete domain w m t a off z b) := by
  induction k generalizing t a fuel with
  | zero =>
    have := h.count
    have := h.limit
    omega
  | succ k ih =>
    obtain ⟨i,p,u,bi,load,bad | ⟨rfl,state,r,f⟩⟩ := h.read live hit
    · exact ⟨i,p,u,a,by omega,load,.inl ⟨⟨bad.1,bad.2.1,h.keep⟩,.read h live bad.2.2⟩⟩
    have idx : u 13 = t 13 := by apply f.kept <;> decide
    have nz : u 14 = t 14 := by apply f.kept <;> decide
    have rem : u 19 = t 19 := by apply f.kept <;> decide
    have limit : u 15 = t 15 := by apply f.kept <;> decide
    have free := f.field.room
    have bounds := state.bounds (by omega) (by omega) (f.out.bound f.input).1
    obtain ⟨j,q,v,bj,store,res⟩ := state.store load bounds.room bounds.live bounds.value
    rcases res with bad | ⟨after,progress,mass,nonzero,next,record,cost,exit⟩
    · exact ⟨i+j,q,v,_,by omega,by rw [← Nat.add_assoc]; exact store,
        .inl ⟨⟨bad.1,bad.2.1,state.storedKeep bounds.room⟩,
          .skip live f state bounds bad.2.2⟩⟩
    have step : Iteration domain w m t a r u v :=
      ⟨live,f,state,bounds,record,after,by omega,by rw [← idx]; exact next,
        mass.trans rem,by rw [← nz]; exact nonzero⟩
    have := after.count
    have := after.limit
    rw [exit] at store
    by_cases empty : v 19 = 0
    · rw [if_pos empty] at store
      exact ⟨i+j,183,v,_,by omega,by rw [← Nat.add_assoc]; exact store,
        .inr ⟨rfl,empty,after,_,.step step (.done empty)⟩⟩
    rw [if_neg empty] at store
    obtain ⟨l,off,z,b,bl,final,result⟩ := ih after store (by omega) (by omega)
    refine ⟨i+j+l,off,z,b,by omega,by rw [← Nat.add_assoc,← Nat.add_assoc]; exact final,?_⟩
    rcases result with error | ⟨endPc,zero,done,fields,tail⟩
    · exact .inl ⟨error.1,.step step error.2⟩
    exact .inr ⟨endPc,zero,done,_,.step step tail⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
