import BatchInvokeCount

/-! Check the sum of the caller's active depth and the callee's
  scanned peak. The compiler forms the negative conditional depth
  first and subtracts that word from the callee's conditional peak. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel origin table : Nat}
  {count : Nat} {live peak : RoutineDepth.Frames}

private theorem loopsValues (op : Alu) (w : Registers) (p n : Nat) :
    let t := callLoops op w p n
    Fixed w t ∧ t 26 = w 26 ∧ t 10 = w 10 ∧ t 12 = w 12 ∧ t 13 = op.signed 32 n ∧
      t 14 = op.plus 0 4 ∧ t 11 = op.addWord (op.signed 32 n) (op.signed 32 p) :=
  ⟨((((Fixed.refl w).put 11 _ (by decide)).put 13 _ (by decide)).put 11 _
    (by decide)).put 14 _ (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem InvokeCode.checkLoops (code : InvokeCode (loadLinked text 0) l) (image : Link.Image text)
    (h : InCall text domain s v w pc d ptr m (l.start+141))
    (data : Invocation domain v m d ptr n count live peak) :
    ∃ t, InCall text domain s v t pc d ptr m
      (if 4 < peak.loops+live.loops then l.reject else l.start+146) ∧
      t 10 = w 10 ∧ t 12 = w 12 ∧ t 13 = live.loops := by
  obtain ⟨fuel, hit⟩ := h.hit
  obtain ⟨keep, desc, pool, num, current, limit, total⟩ := loopsValues rv w peak.loops live.loops
  have := data.reader
  have := data.descriptor
  have := data.limits
  have left : rv.signed 32 live.loops = live.loops := if_pos (by omega)
  have right : rv.signed 32 peak.loops = peak.loops := if_pos (by omega)
  have sum : rv.addWord live.loops peak.loops = peak.loops+live.loops := by
    simp only [rv, addw, sx]; split <;> omega
  rw [left, right, sum] at total
  rw [show rv.plus 0 4 = 4 by decide] at limit
  have step : Link.AtPC text domain s (fuel+5)
      (if 4 < peak.loops+live.loops then l.reject else l.start+146)
      (callLoops rv w peak.loops live.loops) m := by
    apply hit.then_segment image (by decide)
    rw [code.loops, h.descriptor, h.state.reader,
      show rv.plus ptr 16 = ptr+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 464 = v 11+464 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.descriptorAt k (by omega) (by omega)) data.repeats ?_
    refine Link.Reaches.load (fun k lo hi => data.readerAt k (by omega) (by omega)) data.loops ?_
    dsimp only
    rw [limit, total]
    split <;> exact Link.Reaches.tail _ _ _ _
  exact ⟨_, h.advance step keep desc, pool, num, current.trans left⟩

private theorem branchValue {k : Nat} (loops : n ≤ 4) (depth : k ≤ 32) (bound : p ≤ 32) :
    rv.subWord (rv.signed 32 p) (rv.subWord n (rv.signed 32 (n+k))) = p+k := by
  rw [show rv.signed 32 p = p from if_pos (by omega),
    show rv.signed 32 (n+k) = n+k from if_pos (by omega)]
  simp only [rv, subw, sx]
  split <;> split <;> omega

private theorem branchValues (op : Alu) (w : Registers) (depth peak : Nat) :
    let t := callBranches op w depth peak
    Fixed w t ∧ t 26 = w 26 ∧ t 10 = w 10 ∧ t 12 = w 12 ∧ t 11 = op.signed 32 depth ∧
      t 13 = op.plus 0 32 ∧
      t 14 = op.subWord (op.signed 32 peak) (op.subWord (w 13) (op.signed 32 depth)) :=
  ⟨(((((Fixed.refl w).put 11 _ (by decide)).put 14 _ (by decide)).put 13 _
    (by decide)).put 14 _ (by decide)).put 13 _ (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem InvokeCode.checkBranches (code : InvokeCode (loadLinked text 0) l) (image : Link.Image text)
    (h : InCall text domain s v w pc d ptr m (l.start+146))
    (data : Invocation domain v m d ptr n count live peak) (loops : w 13 = live.loops) :
    ∃ t, InCall text domain s v t pc d ptr m
      (if 32 < peak.branches+live.branches then l.reject else l.start+152) ∧
      t 10 = w 10 ∧ t 12 = w 12 ∧ t 11 = live.loops+live.branches := by
  obtain ⟨fuel, hit⟩ := h.hit
  let depth := live.loops+live.branches
  obtain ⟨keep, desc, pool, num, current, limit, total⟩ := branchValues rv w depth peak.branches
  have := data.reader
  have := data.descriptor
  obtain ⟨a,b,_,c⟩ := data.limits
  rw [loops, branchValue a b c] at total
  rw [show rv.plus 0 32 = 32 by decide] at limit
  have step : Link.AtPC text domain s (fuel+6)
      (if 32 < peak.branches+live.branches then l.reject else l.start+152)
      (callBranches rv w depth peak.branches) m := by
    apply hit.then_segment image (by decide)
    rw [code.branches, h.descriptor, h.state.reader,
      show rv.plus ptr 20 = ptr+20 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 460 = v 11+460 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.readerAt k (by omega) (by omega)) data.depth ?_
    refine Link.Reaches.load (fun k lo hi => data.descriptorAt k (by omega) (by omega)) data.conditionals ?_
    dsimp only
    rw [limit, total]
    split <;> exact Link.Reaches.tail _ _ _ _
  have cast : rv.signed 32 depth = depth := if_pos (by unfold depth; omega)
  exact ⟨_, h.advance step keep desc, pool, num, current.trans cast⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
