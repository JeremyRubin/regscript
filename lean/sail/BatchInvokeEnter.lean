import BatchInvokeSave

/-! Install the callee's reader and return COMPLETE through the
  visitor's shared epilogue. Success comes from the register set
  by the ID test, with no new status assignment on this edge. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel origin table : Nat}
  {count : Nat} {live peak : RoutineDepth.Frames}
variable {len : Nat}

def enterReader (m : RAM) (rd p len : Nat) :=
  storeLE (storeLE (storeLE m 8 rd p) 8 (rd+8) len) 8 (rd+16) 0

theorem enterReader.keep {k rd : Nat} (away : k < rd ∨ rd+24 ≤ k) :
    enterReader m rd p len k = m k := by
  unfold enterReader
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]

theorem InCall.complete (h : InCall text domain s v w pc d ptr m (l.reject+1))
    (run : Invoke text l) : CallResult text domain s v pc m true := by
  obtain ⟨_, hit⟩ := h.hit
  have last := hit.then_tail run.image (by decide) (run.ids.stop w)
  have keep : Stable w (put w 10 (rv.plus (w 18) 0)) := by
    intro i quiet _ _
    have ne : i ≠ 10 := by simp [volatile] at quiet; omega
    exact if_neg ne
  obtain ⟨_, saved, eq, done⟩ := finish run.image run.pop h.state.frame keep last
  refine ⟨_, _, saved, eq.trans ?_, done⟩
  change rv.plus (w 18) 0 = _
  rw [h.state.success]
  rfl

theorem InCall.enter (h : InCall text domain s v w pc d ptr m (l.start+167))
    (run : Invoke text l) (room : v 11+24 ≤ 2^64) (apart : v 2 ≤ v 11)
    (bound : ptr+16 ≤ 2^64) (mapped : Mapped domain 16 ptr)
    (body : readLE m 8 ptr = p) (size : readLE m 8 (ptr+8) = len) :
    CallResult text domain s v pc (enterReader m (v 11) p len) true := by
  obtain ⟨fuel, hit⟩ := h.hit
  have step : Link.AtPC text domain s (fuel+6) (l.reject+1)
      (put (put w 10 p) 11 len) (enterReader m (v 11) p len) := by
    apply hit.then_segment run.image (by decide)
    rw [run.code.enter, h.descriptor, h.state.reader,
      show rv.plus ptr 0 = ptr from Nat.mod_eq_of_lt (by omega),
      show rv.plus ptr 8 = ptr+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) body ?_
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) size ?_
    iterate 3 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have fixed := ((Fixed.refl w).put 10 p (by decide)).put 11 len (by decide)
  exact (h.write step fixed rfl (fun k lo => enterReader.keep (by omega))).complete run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
