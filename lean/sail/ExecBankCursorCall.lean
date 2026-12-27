import ExecBankCursorReturn

/-! Selection and signed movement in the inlined bank cursor. The
  absolute branch reads an unsigned word directly into s1. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word pc fuel p len id op pool selector n : Nat}
  {bs tail rest : Bytes}
variable {prev size table count : Nat}

private theorem CallCode.validate (code : CallCode (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+310) w m)
    (frame : Pending domain v w pc m id op pool)
    (sel : readLE m 4 (BankOp.base v+8) = selector)
    (req : Request domain v m pool selector table size id prev count) :
    ∃ t, Pending domain v t pc m id op pool ∧ t 10 = pool ∧ t 13 = selector ∧
      Link.AtPC text domain s (fuel+2+4) (start+316) t m := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have := req.machine
  have := req.room
  have := req.valid
  have := req.small
  let r := put w 13 (rv.signed 32 selector)
  let t := put (put (put r 10 pool) 11 (rv.signed 32 size)) 11 (rv.leftWord (rv.signed 32 size) 1)
  have value : r 13 = selector := by
    change rv.signed 32 selector = selector
    exact if_pos (by omega)
  have next : Link.AtPC text domain s (fuel+2) (start+312) r m := by
    apply hit.then_segment image (by decide)
    rw [code.nonzero,frame.sp,
      show rv.plus (BankOp.base v) 8 = BankOp.base v+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) sel ?_
    change Link.Reaches _ (if r 13 = 0 then _ else _) _ _
    rw [value,if_neg req.valid.1]
    exact Link.Reaches.tail _ _ _ _
  refine ⟨t,?_,rfl,value,?_⟩
  · unfold t r
    iterate 4 refine Pending.put ?_ _ _ (by decide)
    exact frame
  apply next.then_segment image (by decide)
  rw [code.bound,show r 22 = v 10 from frame.machine,
    show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load req.mapped req.deques ?_
  rw [show rv.plus pool 1552 = pool+1552 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => req.poolSpace i (by omega) (by omega)) req.cursorCount ?_
  change Link.Reaches _ (if t 11 < t 13 then _ else _) _ _
  rw [show t 11 = 2 * size from twice _ req.small,show t 13 = selector from value,
    if_neg (Nat.not_lt.mpr req.valid.2)]
  exact Link.Reaches.tail _ _ _ _

private theorem slotFields (alu : Alu) (w : Registers) (n id : Nat) :
    let r := selectSlot alu w n
    let t := put (put r 12 id) 13 (alu.mask (r 13) 1)
    r 11 = alu.shift (alu.plus (w 13) (2^64-1)) 1 ∧
    r 12 = alu.plus (w 10) (r 11) ∧ t 10 = w 10 ∧ t 11 = r 11 ∧
    t 12 = id ∧ t 9 = n ∧ t 13 = alu.mask (w 13) 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem slotIndex (positive : selector ≠ 0) (small : selector ≤ 510) :
    rv.shift (rv.plus selector (2^64-1)) 1 = (selector-1)/2 := by
  have i := Cursor.slot positive small
  rw [show rv.signed 32 selector = selector from if_pos (by omega)] at i
  exact i

private theorem CallCode.select (code : CallCode (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+316) w m)
    (frame : Pending domain v w pc m id op pool) (ptr : w 10 = pool) (sel : w 13 = selector)
    (arg : readLE m 4 (BankOp.base v+28) = n)
    (req : Request domain v m pool selector table size id prev count) :
    ∃ t, Selected domain v t pc m id op pool selector ∧ t 9 = n ∧
      Link.AtPC text domain s (fuel+7)
        (if selector%2 = 0 then start+333 else start+323) t m := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have := req.room
  have := req.valid
  have := req.small
  let r := selectSlot rv w n
  let t := put (put r 12 id) 13 (rv.mask (r 13) 1)
  obtain ⟨idx,addr,base,ix,bank,num,odd⟩ := slotFields rv w n id
  change r 11 = _ at idx
  change r 12 = rv.plus (w 10) (r 11) at addr
  change t 13 = _ at odd
  rw [sel,slotIndex req.valid.1 (by omega)] at idx
  rw [ptr,idx] at addr
  have location : rv.plus (r 12) 1592 = pool+(selector-1)/2+1592 := by
    rw [addr]; simp only [rv,add]; omega
  refine ⟨t,⟨?_,base.trans ptr,ix.trans idx,bank⟩,num,?_⟩
  · unfold t r selectSlot
    iterate 6 refine Pending.put ?_ _ _ (by decide)
    exact frame
  apply hit.then_segment image (by decide)
  rw [code.slot,frame.sp,
    show rv.plus (BankOp.base v) 28 = BankOp.base v+28 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) arg ?_
  change Link.Reaches _ (.read 1 (rv.plus (r 12) 1592) _) _ _
  rw [location]
  refine Link.Reaches.load (fun i lo hi => req.poolSpace i (by omega) (by omega)) req.binding ?_
  rw [sel,show rv.mask selector 1 = selector%2 from Nat.and_two_pow_sub_one_eq_mod selector 1] at odd
  change Link.Reaches _ (if t 13 = 0 then _ else _) _ _
  rw [odd]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem CallCode.advance (code : CallCode (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+323) w m)
    (ready : Selected domain v w pc m id op pool selector) (arg : w 9 = n) (small : n < 2^32)
    (req : Request domain v m pool selector table size id prev count) :
    ∃ t, Selected domain v t pc m id op pool selector ∧
      (0 ≤ ReleaseBatch.nextAge prev n → t 9 = (ReleaseBatch.nextAge prev n).toNat) ∧
      Link.AtPC text domain s (fuel+10)
        (if ReleaseBatch.nextAge prev n < 0 then start+71 else start+333) t m := by
  let r := put (put w 13 table) 14 (rv.left (w 11) 2)
  let t := deltaRegs rv (put r 13 (rv.plus table (r 14))) prev
  have previousSmall : prev < 2^32 := req.previous ▸ read_fits m 4 _
  have sum := distance small previousSmall
  have high : rv.left n 63 = rv.left (rv.signed 32 n) 63 := by
    simp only [rv,sx,slli,Nat.shiftLeft_eq]
    split <;> omega
  have half : rv.right n 1 = rv.shift (rv.signed 32 n) 1 := by
    simp only [rv,srlw,sx,Nat.shiftRight_eq_div_pow,show 1%32 = 1 from rfl]
    split <;> split <;> omega
  have value : t 9 =
      rv.plus (rv.xor (rv.shift (rv.signed 32 n) 1)
        (srai (rv.left (rv.signed 32 n) 63) 63)) prev := by
    rw [← high,← half,← arg]; rfl
  refine ⟨t, ⟨?_,ready.ptr,ready.slot,ready.bound⟩,
    fun h => value.trans (sum.2 h), ?_⟩
  · unfold t deltaRegs r
    iterate 9 refine Pending.put ?_ _ _ (by decide)
    exact ready.toPending
  have := req.room
  apply hit.then_segment image (by decide)
  rw [code.relative, ready.ptr, show rv.plus pool 1568 = pool+1568 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => req.poolSpace i (by omega) (by omega)) req.pointer ?_
  change Link.Reaches _ (.read 4 (rv.plus (rv.plus table (rv.left (w 11) 2)) 0) _) _ _
  rw [req.location ready.slot]
  refine Link.Reaches.load req.ageSpace req.previous ?_
  have negative : rv.signedKey (t 9) < rv.signedKey 0 ↔ ReleaseBatch.nextAge prev n < 0 :=
    by rw [value]; exact sum.1
  change Link.Reaches _ (if rv.signedKey (t 9) < rv.signedKey 0 then _ else _) _ _
  simp only [negative]
  split <;> exact Link.Reaches.tail _ _ _ _

open ReleaseBatch

theorem CallCode.run (code : CallCode (loadLinked text 0) start word)
    (layout : BankOp.Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+310) w m)
    (frame : Pending domain v w pc m id op pool)
    (sel : readLE m 4 (BankOp.base v+8) = selector)
    (arg : readLE m 4 (BankOp.base v+28) = n)
    (req : Request domain v m pool selector table size id prev count) :
    Returned text domain s v pc start id op pool (position table selector) m
      (resolved selector prev n count) := by
  obtain ⟨_, pending, ptr, index, checked⟩ := code.validate image hit frame sel req
  obtain ⟨_, ready, number, next⟩ := code.select image checked pending ptr index arg req
  by_cases relative : selector%2 = 1
  · rw [if_neg (by omega : selector%2 ≠ 0)] at next
    have small : n < 2^32 := arg ▸ read_fits m 4 _
    obtain ⟨_, live, sum, finish⟩ := code.advance image next ready number small req
    by_cases neg : nextAge prev n < 0
    · rw [if_pos neg] at finish
      simp only [resolved, target, if_pos relative, if_neg (show ¬(0 ≤ nextAge prev n ∧
        (nextAge prev n).toNat < count) by omega)]
      exact live.toFrame.abort layout image finish
    have valid : 0 ≤ nextAge prev n := by omega
    rw [if_neg neg] at finish
    simp only [resolved, target, if_pos relative, valid, true_and]
    exact code.bounded layout image finish live req (sum valid)
  rw [if_pos (by omega : selector%2 = 0)] at next
  simp only [resolved, target, if_neg relative, Int.natCast_nonneg, true_and, Int.toNat_natCast]
  exact code.bounded layout image next ready req number

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
