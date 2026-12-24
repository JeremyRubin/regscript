import BatchInvokeCode
import RegScript.RoutineDepth

/-! The unsigned count check uses a sign-extended word on each
  side. Both counts fit in a byte. Validate the live count before
  reading either of the callee's depth summaries. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel origin table : Nat}
  {count : Nat} {live peak : RoutineDepth.Frames}

structure Invocation (domain : Nat → Prop) (v : Registers) (m : RAM) (d ptr n count : Nat)
    (live peak : RoutineDepth.Frames) : Prop where
  machine : v 10+360 ≤ 2^64
  machineAt : Mapped domain 360 (v 10)
  reader : v 11+472 ≤ 2^64
  readerAt : Mapped domain 472 (v 11)
  pool : d+1876 ≤ 2^64
  poolAt : Mapped domain 1876 d
  descriptor : ptr+32 ≤ 2^64
  descriptorAt : Mapped domain 32 ptr
  value : readLE m 8 (v 10+352) = d
  number : callCount m d = n
  size : readLE m 4 (d+1544) = count
  bounded : n ≤ 255 ∧ count ≤ 255
  loops : readLE m 4 (v 11+464) = live.loops
  depth : readLE m 4 (v 11+460) = live.loops+live.branches
  repeats : readLE m 4 (ptr+16) = peak.loops
  conditionals : readLE m 4 (ptr+20) = peak.branches
  limits : live.loops ≤ 4 ∧ live.branches ≤ 32 ∧ peak.loops ≤ 4 ∧ peak.branches ≤ 32

structure InCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers)
    (pc d ptr : Nat) (m : RAM) (loc : Nat) : Prop where
  hit : ∃ fuel, Link.AtPC text domain s fuel loc w m
  state : Active domain v pc d w m
  descriptor : w 26 = ptr

variable {loc next : Nat}

theorem InCall.advance (h : InCall text domain s v w pc d ptr m loc)
    (step : Link.AtPC text domain s fuel next t m) (keep : Fixed w t) (same : t 26 = w 26) :
    InCall text domain s v t pc d ptr m next :=
  ⟨⟨_, step⟩, h.state.move keep, same.trans h.descriptor⟩

private theorem countValues (op : Alu) (w : Registers) (d n count : Nat) :
    let t := countRegs op w d n count
    Fixed w t ∧ t 26 = w 26 ∧ t 10 = d ∧ t 12 = n ∧ t 13 = op.addWord n 0 ∧
      t 11 = op.signed 32 count :=
  ⟨((((Fixed.refl w).put 10 _ (by decide)).put 12 _ (by decide)).put 11 _
    (by decide)).put 13 _ (by decide), rfl, rfl, rfl, rfl, rfl⟩

theorem InvokeCode.checkCount (code : InvokeCode (loadLinked text 0) l) (image : Link.Image text)
    (h : InCall text domain s v w pc d ptr m (l.start+136))
    (data : Invocation domain v m d ptr n count live peak) :
    ∃ t, InCall text domain s v t pc d ptr m (if n ≥ count then l.reject else l.start+141) ∧
      t 10 = d ∧ t 12 = n := by
  obtain ⟨fuel, hit⟩ := h.hit
  obtain ⟨keep, descriptor, pool, number, signed, size⟩ := countValues rv w d n count
  have := data.machine
  have := data.pool
  have := data.bounded
  have cast : rv.addWord n 0 = n := by simp only [rv, addw, sx]; split <;> omega
  rw [cast] at signed
  rw [show rv.signed 32 count = count from if_pos (by omega)] at size
  have step : Link.AtPC text domain s (fuel+5) (if n ≥ count then l.reject else l.start+141)
      (countRegs rv w d n count) m := by
    apply hit.then_segment image (by decide)
    rw [code.count, h.state.machine,
      show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.machineAt k (by omega) (by omega)) data.value ?_
    rw [show rv.plus d 1848 = d+1848 from Nat.mod_eq_of_lt (by omega),
      show rv.plus d 1544 = d+1544 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.poolAt k (by omega) (by omega)) data.number ?_
    refine Link.Reaches.load (fun k lo hi => data.poolAt k (by omega) (by omega)) data.size ?_
    dsimp only
    rw [signed, size]
    split <;> exact Link.Reaches.tail _ _ _ _
  exact ⟨_, h.advance step keep descriptor, pool, number⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
