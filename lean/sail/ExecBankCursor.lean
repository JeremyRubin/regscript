import ExecBankCursorEnter
import ExecBankCursorRead
import ExecBankCursorCommit

/-! Run a checked selector against the current age. Both addressing
  modes join at the live-count check before publishing either output. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel pool bank age pos id count prev selector n table len value : Nat}

open ReleaseBatch

private theorem Code.reload (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+45) w a)
    (frame : Frame domain v w pc a) (data : Bound domain v pool bank age pos id m a)
    (where_ : w 8 = pos) (poolEq : w 9 = pool) (dest : w 18 = age) (fromPtr : w 19 = bank)
    (word : w 11 = value) (live : readLE m 4 (pool+24 * id+12) = count) :
    Link.ThroughMemory text domain
      (fun back => Result text domain back v pc bank age pos id m
        (if value < count then some value else none)) s := by
  have := data.space.outputs
  have := data.space.room
  have := data.small
  let t := put (put (put w 15 (rv.signed 32 id)) 14 (rv.plus (w 18) 0)) 10 (rv.plus (w 9) 0)
  have step : Link.AtPC text domain s (fuel+3) (start+48) t a := by
    apply hit.then_segment image (by decide)
    rw [code.bank, fromPtr, show rv.plus bank 0 = bank from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load data.space.bankOut data.output (Link.Reaches.tail _ _ _ _)
  have ready : Frame domain v t pc a := by
    unfold t
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have targetEq : t 14 = age := by
    change rv.plus (w 18) 0 = age
    rw [dest]
    exact Nat.mod_eq_of_lt (by omega)
  have poolAt : t 10 = pool := by
    change rv.plus (w 9) 0 = pool
    rw [poolEq]
    exact Nat.mod_eq_of_lt (by omega)
  exact code.bounded image step ready data where_ targetEq word poolAt
    (show rv.signed 32 id = id from if_pos (by omega)) live

theorem Code.run (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (args : Input domain v pc m selector n table len id prev count) :
    Link.ThroughMemory text domain
      (fun back => Result text domain back v pc (v 13) (v 14) (Cursor.position table selector)
        id m (resolved selector prev n count)) s := by
  obtain ⟨u, held, stack, data, poolEq, sel, arg, bankEq, ageEq, byte, index, startAt⟩ :=
    code.enter image hit args
  obtain ⟨w, frame, bound, posEq, baseEq, number, out, dest, which, step⟩ :=
    code.addressOf image startAt stack data args.pointer poolEq sel arg bankEq ageEq byte index
  suffices result : Link.ThroughMemory text domain
      (fun back => Result text domain back u pc (v 13) (v 14) (Cursor.position table selector)
        id m (resolved selector prev n count)) s from result.map fun _ ans => ans.before held
  by_cases relative : selector%2 = 1
  · rw [if_pos relative] at step
    apply (code.readAge image step frame bound posEq baseEq number out dest args.previous).bind
    rintro back ⟨t, z, saved, same, slot, pool, age, bank, distance, prior, ready, cover⟩
    obtain ⟨r, now, dst, ptr, atAge, atBank, sum, finish⟩ :=
      code.advance image ready cover saved distance args.number prior
    by_cases neg : nextAge prev n < 0
    · rw [if_pos neg] at finish
      simp only [resolved, target, if_pos relative, if_neg (show ¬(0 ≤ nextAge prev n ∧
        (nextAge prev n).toNat < count) by omega)]
      exact .done (same.abort now code image finish)
    have valid : 0 ≤ nextAge prev n := by omega
    rw [if_neg neg] at finish
    simp only [resolved, target, if_pos relative, valid, true_and]
    exact code.reload image finish now same (dst.trans slot) (ptr.trans pool)
      (atAge.trans age) (atBank.trans bank) (sum valid) args.live
  rw [if_neg relative] at step
  have jump := step.then_tail image (by decide) (code.absolute rv w)
  have clear : rv.right (rv.left (w 12) 32) 32 = n := by rw [number]; exact unsigned args.number
  simp only [resolved, target, if_neg relative, Int.natCast_nonneg, true_and, Int.toNat_natCast]
  exact code.bounded image jump ((frame.put 11 _ (by decide)).put 11 _ (by decide))
    bound posEq dest clear baseEq which args.live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
