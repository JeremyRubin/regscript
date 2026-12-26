import BatchPeekCode
import ExecBankCursorMath

/-! The cursor success path supplies an in-range bank and age.
    Both loads in rs_deque_peek therefore pass their checks before
    converting the age to a forward offset. -/
namespace RegScript.RV64.SailProof.Batch.Peek

open BatchId

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w probe : Registers} {s : Cpu} {m : RAM} {l : Site}
  {text : List Nat} {pc helper fuel d id age lengths arena first count index ptr row : Nat}
  {b : ReleaseDirectory.Bank} {banks : List ReleaseMachine.Bank}

structure Live (domain : Nat → Prop) (v w : Registers) (pc : Nat) (l : Site) (m : RAM)
    (d index ptr : Nat) : Prop extends Active domain v pc d w m where
  link : w 1 = address (l.start+68)
  out : w 13 = base v+48
  dest : w 22 = index
  descriptor : w 26 = ptr

theorem Live.temp (h : Live domain v w pc l m d index ptr) (i n : Nat)
    (ok : volatile i = true ∧ i ≠ 1 ∧ i ≠ 13) :
    Live domain v (put w i n) pc l m d index ptr := by
  refine ⟨h.toActive.move ((Fixed.refl w).put i n (.inl ok.1)), ?_, ?_, ?_, ?_⟩
  · exact (if_neg (Ne.symm ok.2.1)).trans h.link
  · exact (if_neg (Ne.symm ok.2.2)).trans h.out
  · exact (if_neg (by rintro rfl; have := ok.1; contradiction)).trans h.dest
  exact (if_neg (by rintro rfl; have := ok.1; contradiction)).trans h.descriptor

structure Address (domain : Nat → Prop) (v w : Registers) (pc : Nat) (l : Site) (m : RAM)
    (d index ptr row arena lengths fwd : Nat) : Prop extends Live domain v w pc l m d index ptr where
  bank : w 11 = row
  table : w 15 = lengths
  storage : w 16 = arena
  forward : w 12 = fwd

def Found (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (l : Site) (helper : Nat) (m : RAM) (d index ptr p len : Nat) :=
  ∃ fuel t, Live domain v t pc l m d index ptr ∧ t 12 = p ∧ t 10 = len ∧
    Link.AtPC text domain s fuel (helper+43) t m

theorem Code.enter (code : Code (loadLinked text 0) l helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (l.start+62) w m)
    (active : Active domain v pc d w m) (stack : Mapped domain 176 (base v))
    (slot : Field domain v 8 (v 10+344)) (pool : readLE m 8 (v 10+344) = d)
    (selected : readLE m 4 (base v+44) = id) (distance : readLE m 8 (base v+32) = age)
    (small : id < 64) :
    ∃ t, Live domain v t pc l m d (w 22) (w 26) ∧ t 10 = d ∧ t 11 = id ∧ t 12 = age ∧
      Link.AtPC text domain s (fuel+4+2) helper t m := by
  have := slot.fits
  have := active.frame.room
  have top := active.frame.top
  rw [active.sp] at top
  let u := put (put (put (put w 10 d) 11 id) 12 age) 13 (base v+48)
  have ready : Link.AtPC text domain s (fuel+4) (l.start+66) u m := by
    apply hit.then_segment image (by decide)
    rw [code.setup, active.machine, active.sp,
      show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 44 = base v+44 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 32 = base v+32 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 48 = base v+48 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load slot.mapped pool ?_
    refine Link.Reaches.load (fun i lo hi => stack i (by omega) (by omega)) selected ?_
    refine Link.Reaches.load (fun i lo hi => stack i (by omega) (by omega)) distance ?_
    dsimp only
    rw [show rv.signed 32 id = id from if_pos (by omega)]
    exact Link.Reaches.tail _ _ _ _
  have call := ready.then_tail image (by decide) (Replay.direct_call code.call _)
  refine ⟨put u 1 (address (l.start+68)), ⟨active.move ?_, rfl,rfl,rfl,rfl⟩, rfl,rfl,rfl,call⟩
  unfold u
  iterate 5 refine Fixed.put ?_ _ _ (by decide)
  exact .refl _

private theorem rowFields (alu : Alu) (w : Registers) :
    rowRegs alu w 11 =
      alu.plus (w 10) (alu.minus (alu.right (alu.left (w 11) 32) 27)
        (alu.right (alu.left (w 11) 32) 29)) := rfl

private theorem rowLive (live : Live domain v w pc l m d index ptr) (alu : Alu) (n count : Nat) :
    Live domain v (put (rowRegs alu (put w 14 n)) 14 count) pc l m d index ptr := by
  unfold rowRegs
  iterate 7 refine Live.temp ?_ _ _ (by decide)
  exact live

private theorem Code.rowStep {u : Registers}
    (code : Code (loadLinked text 0) l helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+2) w m)
    (eq : rowRegs rv w = u) (addr : u 11 = row) (dist : u 12 = age)
    (data : SourceOp.Row domain m row arena b first count) (inside : age < count) :
    Link.AtPC text domain s (fuel+7) (helper+9) (put u 14 count) m := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.bank, eq]
  dsimp only
  rw [addr, show rv.plus row 12 = row+12 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.countEq ?_
  change Link.Reaches _ (if u 12 ≥ count then _ else _) _ _
  rw [dist, if_neg (by omega)]
  exact Link.Reaches.tail _ _ _ _

private theorem rowSame (alu : Alu) (w : Registers) (n : Nat) :
    let u := rowRegs alu w
    (put u 14 n) 10 = w 10 ∧ (put u 14 n) 11 = u 11 ∧ (put u 14 n) 12 = w 12 ∧
      (put u 14 n) 14 = n ∧ u 12 = w 12 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Code.liveCount (code : Code (loadLinked text 0) l helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel helper w m)
    (live : Live domain v w pc l m d index ptr)
    (pool : w 10 = d) (bank : w 11 = id) (dist : w 12 = age)
    (memory : SourceOp.Banks domain m probe d lengths arena banks) (valid : id < banks.length)
    (data : SourceOp.Row domain m (d+24 * id) arena b first count) (inside : age < count) :
    ∃ t, Live domain v t pc l m d index ptr ∧ t 10 = d ∧ t 11 = d+24 * id ∧ t 12 = age ∧
      t 14 = count ∧ Link.AtPC text domain s (fuel+2+7) (helper+9) t m := by
  have := memory.room
  have := memory.bound
  let r := put w 14 banks.length
  have atRow : Link.AtPC text domain s (fuel+2) (helper+2) r m := by
    apply hit.then_segment image (by decide)
    rw [code.pool, pool, show rv.plus d 1540 = d+1540 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => memory.mapped i (by omega) (by omega)) memory.count ?_
    dsimp only
    rw [show rv.signed 32 banks.length = banks.length from if_pos (by omega)]
    change Link.Reaches _ (if w 11 ≥ banks.length then _ else _) _ _
    rw [bank, if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  let u := rowRegs rv r
  have addr : u 11 = d+24 * id := by
    unfold u
    rw [rowFields, show r 10 = d from pool, show r 11 = id from bank,
      BankOp.Cursor.rowOffset (by omega) memory.room]
  have held := rowLive live rv banks.length count
  obtain ⟨machine, here, distance, n, source⟩ := rowSame rv r count
  exact ⟨_, held, machine.trans pool, here.trans addr, distance.trans dist, n,
    code.rowStep image atRow rfl addr (source.trans dist) data inside⟩

theorem Code.offsetsAt (code : Code (loadLinked text 0) l helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+9) w m)
    (live : Live domain v w pc l m d index ptr)
    (pool : w 10 = d) (bank : w 11 = row) (dist : w 12 = age) (size : w 14 = count)
    (memory : SourceOp.Banks domain m probe d lengths arena banks)
    (small : count ≤ 520000) (valid : age < count) :
    ∃ t, Address domain v t pc l m d index ptr row arena lengths (count-1-age) ∧
      Link.AtPC text domain s (fuel+4) (helper+13) t m := by
  let u := put (put (put (put w 12 (rv.xor age (2^64-1))) 15 lengths) 16 arena) 12 (count-1-age)
  have := memory.room
  refine ⟨u, ⟨?_, bank, rfl, rfl, rfl⟩, ?_⟩
  · unfold u
    iterate 4 refine Live.temp ?_ _ _ (by decide)
    exact live
  apply hit.then_segment image (by decide)
  rw [code.offsets, pool, dist, show rv.plus d 1560 = d+1560 from Nat.mod_eq_of_lt (by omega),
    show rv.plus d 1584 = d+1584 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => memory.mapped i (by omega) (by omega)) memory.table
    (.load (fun i lo hi => memory.mapped i (by omega) (by omega)) memory.base ?_)
  simp [put, size, SourceOp.newest small valid]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch.Peek
