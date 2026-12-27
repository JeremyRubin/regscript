import ExecBankReadFrame
import PushSelect

/-! The resolved age must be below the live count before the
  helper can convert from newest to oldest indexing. -/
namespace RegScript.RV64.SailProof.BankOp.Read

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge SourceOp

variable {text : List Nat} {domain : Nat → Prop} {m a z : RAM} {s : Cpu}
  {v w t u : Registers} {start pc fuel pool id workspace width len p helper writer : Nat}
  {row first fwd capacity count age arena lengths i j : Nat} {d : ReleaseDirectory.Bank}
  {work : Work} {bank : ReleaseMachine.Bank} {xs : Bytes}

theorem Code.invoke (code : Code (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+248) w m)
    (aged : Aged domain v w pc m id 0 pool age) :
    ∃ t, Live domain v t pc start m ∧ t 11 = id ∧ t 12 = age ∧
      Link.AtPC text domain s (fuel+4+2) helper t m := by
  have := aged.stack.top
  have := aged.stack.fits 2
  have fits : ∀ i, w i < 2^64 := by
    apply PolicyOp.Size.AtWord.fits hit aged.stack.fits
    intro i other
    exact aged.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
  let u := put (put (put (put w 8 (v 13)) 13 (base v+8)) 18 (v 10)) 12 age
  have ready : Link.AtPC text domain s (fuel+4) (start+252) u m := by
    apply hit.then_tail image (by decide)
    rw [code.setup, aged.dst, aged.sp, aged.machine,
      show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (aged.stack.fits 13),
      show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (aged.stack.fits 10),
      show rv.plus (w 9) 0 = age from (Nat.mod_eq_of_lt (fits 9)).trans aged.age,
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
  have call := ready.then_tail image (by decide) (Replay.direct_call code.call _)
  refine ⟨put u 1 (address (start+254)), ?_, aged.bank, rfl, call⟩
  refine ⟨?_, aged.machine, rfl, rfl, rfl, rfl⟩
  unfold u
  iterate 5 refine Frame.put ?_ _ _ (by decide)
  exact aged.toFrame

theorem Live.target {atWord : Nat} (live : Live domain v w pc start m)
    (hit : Link.AtPC text domain s fuel atWord w m) :
    jalrTarget (w 1) 0 = address (start+254) := by
  have fits : ∀ i, w i < 2^64 := by
    apply PolicyOp.Size.AtWord.fits hit live.stack.fits
    intro i other
    exact live.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
  rw [live.link, target_aligned (live.link ▸ fits 1) (by unfold address origin; omega)]

theorem Code.reject (code : Code (loadLinked text 0) start helper)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (helper+47) w m)
    (live : Live domain v w pc start m) : PolicyOp.Answer text domain s v pc m false := by
  have back : Link.AtPC text domain s (fuel+2) (start+254) (put w 10 0) m := by
    apply hit.then_segment image (by decide)
    rw [code.short, live.target hit, dispatch_zero]
    exact Link.Reaches.tail _ _ _ _
  have test := code.check (put w 10 0)
  rw [if_pos (by rfl)] at test
  exact (live.toFrame.put 10 0 (by decide)).answer layout image
    (back.then_tail image (by decide) test) rfl

theorem Code.poolAt {n : Nat}
    (code : Code (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel helper w m)
    (live : Live domain v w pc start m) (bank : w 11 = id) (dist : w 12 = age)
    (machine : PolicyOp.VerifyMachine domain v m work)
    (ptr : readLE m 8 (v 10+344) = pool) (memory : PushOp.Pool domain m pool n) (valid : id < n)
    : ∃ r, Live domain v r pc start m ∧ r 11 = id ∧ r 12 = age ∧ r 14 = pool ∧
      Link.AtPC text domain s (fuel+3) (helper+3) r m := by
  have := memory.room
  have := memory.bound
  have := machine.room
  let r := put (put w 14 pool) 15 n
  have atRow : Link.AtPC text domain s (fuel+3) (helper+3) r m := by
    apply hit.then_segment image (by decide)
    rw [code.pool, live.machine,
      show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => machine.mapped i (by omega) (by omega)) ptr ?_
    rw [show rv.plus pool 1540 = pool+1540 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => memory.mapped i (by omega) (by omega)) memory.count ?_
    dsimp only
    rw [show rv.signed 32 n = n from if_pos (by omega)]
    change Link.Reaches _ (if w 11 ≥ n then _ else _) _ _
    rw [bank, if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  exact ⟨r, (live.temp 14 pool (by decide)).temp 15 n (by decide), bank, dist, rfl, atRow⟩

private theorem selectRow (code : Code (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+3) w m)
    (live : Live domain v w pc start m) (bank : w 11 = id) (dist : w 12 = age)
    (addr : w 14 = pool) (small : id < 64) (room : pool+1592 ≤ 2^64)
    (data : Row domain m (pool+24 * id) arena d first count) :
    ∃ t, Live domain v t pc start m ∧ t 11 = pool+24 * id ∧ t 12 = age ∧
      t 14 = pool ∧ t 15 = count ∧ Link.AtPC text domain s (fuel+6)
        (if age ≥ count then helper+47 else helper+9) t m := by
  let x := rv.left id 3
  let y := rv.left id 5
  let t := put (put (put (put (put w 15 x) 11 y) 11 (rv.minus y x)) 11 (pool+24 * id)) 15 count
  have fields : Live domain v t pc start m := by
    unfold t
    iterate 5 refine Live.temp ?_ _ _ (by decide)
    exact live
  refine ⟨t, fields, rfl, dist, addr, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.bank]
  simp [rowRegs, put, bank, addr, dist, rowOffset small room,
    show rv.plus (pool+24 * id) 12 = pool+24 * id+12 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.countEq ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.readCount {n : Nat}
    (code : Code (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel helper w m)
    (live : Live domain v w pc start m) (bank : w 11 = id) (dist : w 12 = age)
    (machine : PolicyOp.VerifyMachine domain v m work)
    (ptr : readLE m 8 (v 10+344) = pool) (memory : PushOp.Pool domain m pool n) (valid : id < n)
    (data : Row domain m (pool+24 * id) arena d first count) :
    ∃ t, Live domain v t pc start m ∧ t 11 = pool+24 * id ∧ t 12 = age ∧
      t 14 = pool ∧ t 15 = count ∧ Link.AtPC text domain s (fuel+3+6)
        (if age ≥ count then helper+47 else helper+9) t m := by
  obtain ⟨_, next, selected, pos, addr, ready⟩ :=
    code.poolAt image hit live bank dist machine ptr memory valid
  exact selectRow code image ready next selected pos addr (Nat.lt_of_lt_of_le valid memory.bound)
    memory.room data

theorem Code.offsetsAt {n : Nat}
    (code : Code (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+9) w m)
    (live : Live domain v w pc start m) (bank : w 11 = row) (dist : w 12 = age)
    (base : w 14 = pool) (size : w 15 = count)
    (memory : PushOp.Pool domain m pool n)
    (table : readLE m 8 (pool+1560) = lengths) (storage : readLE m 8 (pool+1584) = arena)
    (small : count ≤ 520000) (valid : age < count) :
    ∃ t, Address domain v t pc start m row arena lengths (count-1-age) ∧
      Link.AtPC text domain s (fuel+4) (helper+13) t m := by
  let u := put (put (put (put w 12 (rv.xor age (2^64-1))) 16 lengths) 14 arena) 15 (count-1-age)
  have := memory.room
  refine ⟨u, ⟨?_, bank, rfl, rfl, rfl⟩, ?_⟩
  · unfold u
    iterate 4 refine Live.temp ?_ _ _ (by decide)
    exact live
  apply hit.then_segment image (by decide)
  rw [code.offsets, base, dist, show rv.plus pool 1560 = pool+1560 from Nat.mod_eq_of_lt (by omega),
    show rv.plus pool 1584 = pool+1584 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => memory.mapped i (by omega) (by omega)) table
    (.load (fun i lo hi => memory.mapped i (by omega) (by omega)) storage ?_)
  simp [put, size, newest small valid]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Read
