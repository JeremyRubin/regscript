import ExecHashPathLoopCode

/-! For a width of one through eight, the compiler forms a pointer to
  the last height byte with OR. This uses stack alignment at entry. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start fuel index width size depth h : Nat}

structure PathLevel (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (index width size depth h : Nat) : Prop extends Frame domain v w pc m where
  machine : w 9 = v 10
  dst : w 8 = v 13
  len : w 18 = size
  idx : w 19 = index
  levels : w 20 = depth
  endByte : w 21 = base v+64+(width-1)
  current : w 22 = base v+32
  stop : w 23 = depth+1
  before : w 24 = base v+63
  sibling : w 25 = base v+232
  height : w 26 = h
  levelByte : w 27 = base v+72+(width-1)

private theorem heightOffset (aligned : base v % 8 = 0) (high : width ≤ 8) :
    rv.join (base v+72) (width-1) = base v+72+(width-1) := by
  have eq : base v+72 = 2^3*((base v+72)/8) := by omega
  exact (congrArg (fun x => rv.join x (width-1)) eq).trans
    ((Nat.two_pow_add_eq_or_of_lt (i := 3) (b := width-1) (by omega) _).symm.trans
      (congrArg (· + (width-1)) eq.symm))

theorem PathLoopCode.beginLoop (code : PathLoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+417) w m)
    (live : PathLive domain v w pc m index width size depth)
    (aligned : base v % 8 = 0) (high : width ≤ 8) (small : depth ≤ 127) :
    ∃ t, PathLevel domain v t pc m index width size depth 1 ∧
      Link.AtPC text domain s (fuel+9) (start+426) t m := by
  have := live.stack.top
  have := live.stack.fits 2
  have plus (n : Nat) (ok : n < 1312) : rv.plus (w 2) n = base v+n := by
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have frame : Frame domain v (pathLoopStart rv w) pc m := by
    unfold pathLoopStart
    iterate 9 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  refine ⟨_, ⟨frame,live.machine,live.dst,live.len,live.idx,live.levels,?_,
    plus 32 (by decide), ?_, plus 63 (by decide), plus 232 (by decide), rfl, ?_⟩,
    hit.then_tail image (by decide) (code.enter rv w)⟩
  · change rv.plus (rv.plus (w 2) 64) (w 21) = _
    rw [plus 64 (by decide), live.high]
    exact Nat.mod_eq_of_lt (by omega)
  · change rv.plus (w 20) 1 = _
    rw [live.levels]
    exact Nat.mod_eq_of_lt (by omega)
  change rv.join (rv.plus (w 2) 72) (w 21) = _
  rw [plus 72 (by decide), live.high]
  exact heightOffset aligned high

theorem PathLevel.restore (live : PathLevel domain v w pc m index width size depth h)
    (frame : Frame domain v t pc a)
    (regs : ∀ i, i ≠ 1 → i ≠ 22 → volatile i = false → t i = w i)
    (cur : t 22 = w 22) : PathLevel domain v t pc a index width size depth h := by
  refine ⟨frame,?_,?_,?_,?_,?_,?_,cur.trans live.current,?_,?_,?_,?_,?_⟩
  all_goals rw [regs _ (by decide) (by decide) rfl]
  all_goals first | exact live.machine | exact live.dst | exact live.len | exact live.idx |
    exact live.levels | exact live.endByte | exact live.stop | exact live.before |
    exact live.sibling | exact live.height | exact live.levelByte

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
