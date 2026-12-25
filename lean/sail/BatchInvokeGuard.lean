import BatchInvokeLimits

/-! Execution enters the call guards only after the argument loop.
  Rejection returns INVALID with unchanged RAM. Admission gives
  the count, pool and depth needed to push a suspended reader. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel origin table : Nat}
  {count : Nat} {live peak : RoutineDepth.Frames}

structure Invoke (text : List Nat) (l : Site) : Prop where
  image : Link.Image text
  ids : Layout (loadLinked text 0) l
  pop : Pop (loadLinked text 0) l
  order : Order (loadLinked text 0) l
  code : InvokeCode (loadLinked text 0) l

def admitted (n count : Nat) (live peak : RoutineDepth.Frames) :=
  n < count ∧ peak.loops+live.loops ≤ RoutineDepth.repeatLimit ∧
    peak.branches+live.branches ≤ RoutineDepth.conditionalLimit

instance (n count : Nat) (live peak : RoutineDepth.Frames) :
    Decidable (admitted n count live peak) := by unfold admitted; infer_instance

def CallResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) (ok : Bool) :=
  ∃ fuel t, Preserved v t ∧ t 10 = ok.toNat ∧ Link.AtPC text domain s fuel pc t m

def CanPush (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (v : Registers) (pc d ptr : Nat) (m : RAM) (n depth : Nat) :=
  ∃ t, InCall text domain s v t pc d ptr m (l.start+152) ∧ t 10 = d ∧ t 12 = n ∧ t 11 = depth

theorem Invoke.enter (run : Invoke text l) (h : InCall text domain s v w pc d ptr m (l.start+97))
    (data : Invocation domain v m d ptr n count live peak) (exec : v 13 = 0)
    (flag : inDefinition v m = 0) :
    ∃ t, InCall text domain s v t pc d ptr m (l.start+136) := by
  obtain ⟨fuel, hit⟩ := h.hit
  have := data.reader
  have next : Link.AtPC text domain s (fuel+2) (l.start+107) (put w 10 0) m := by
    apply hit.then_segment run.image (by decide)
    rw [run.order.flag, h.state.reader,
      show rv.plus (v 11) 468 = v 11+468 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => data.readerAt k (by omega) (by omega)) flag
      (Link.Reaches.tail _ _ _ _)
  have step : Link.AtPC text domain s (fuel+2+1) (l.start+136) (put w 10 0) m := by
    apply next.then_tail run.image (by decide)
    rw [run.order.main, if_pos (show put w 10 0 19 = 0 from h.state.scan.trans exec)]
  exact ⟨_, h.advance step ((Fixed.refl w).put 10 0 (by decide)) rfl⟩

theorem InCall.reject (h : InCall text domain s v w pc d ptr m l.reject)
    (run : Invoke text l) : CallResult text domain s v pc m false := by
  obtain ⟨_, hit⟩ := h.hit
  obtain ⟨_, saved, invalid, done⟩ := h.state.reject run.image run.ids run.pop hit
  exact ⟨_, _, saved, invalid, done⟩

theorem Invoke.guard (run : Invoke text l)
    (h : InCall text domain s v w pc d ptr m (l.start+136))
    (data : Invocation domain v m d ptr n count live peak) :
    if admitted n count live peak then
      CanPush text domain s l v pc d ptr m n (live.loops+live.branches)
    else CallResult text domain s v pc m false := by
  have limits : admitted n count live peak ↔ n < count ∧ peak.loops+live.loops ≤ 4 ∧
      peak.branches+live.branches ≤ 32 := Iff.rfl
  obtain ⟨_, number, pool, idx⟩ := run.code.checkCount run.image h data
  by_cases full : n ≥ count
  · rw [if_pos full] at number
    rw [if_neg (mt limits.mp (by omega))]
    exact number.reject run
  rw [if_neg full] at number
  obtain ⟨_, loops, pool', idx', current⟩ := run.code.checkLoops run.image number data
  by_cases high : 4 < peak.loops+live.loops
  · rw [if_pos high] at loops
    rw [if_neg (mt limits.mp (by omega))]
    exact loops.reject run
  rw [if_neg high] at loops
  obtain ⟨_, branches, pool'', idx'', depth⟩ := run.code.checkBranches run.image loops data current
  by_cases deep : 32 < peak.branches+live.branches
  · rw [if_pos deep] at branches
    rw [if_neg (mt limits.mp (by omega))]
    exact branches.reject run
  rw [if_neg deep] at branches
  rw [if_pos (limits.mpr (by omega))]
  exact ⟨_, branches, pool''.trans (pool'.trans pool), idx''.trans (idx'.trans idx), depth⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
