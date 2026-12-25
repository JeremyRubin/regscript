import ExecHashChainLength

/-! Check the packed widths, node size, and counter interval before
  the CHAIN fee calculation. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {pc start fuel pre n first len : Nat} {packed stop : UInt8} {work : Work}

private theorem chainShape.values (field : w 10 = packed.toNat) (sum : w 11 = pre)
    (room : pre ≤ 520*64) :
    let t := chainShape rv w
    t 17 = 1+packed.toNat/32 ∧ t 18 = 1+packed.toNat%32 ∧
      t 20 = pre+(1+packed.toNat/32)+(1+packed.toNat%32) := by
  have fields (op : Alu) :
      let t := chainShape op w
      let width := op.plus (op.right (w 10) 5) 1
      let size := op.plus (op.mask (w 10) 31) 1
      t 17 = width ∧ t 18 = size ∧ t 20 = op.plus (w 11) (op.plus size width) :=
    ⟨rfl, rfl, rfl⟩
  obtain ⟨width,size,total⟩ := fields rv
  have high : rv.right (w 10) 5 = packed.toNat/32 := by
    rw [field]
    exact Nat.shiftRight_eq_div_pow _ _
  have low : rv.mask (w 10) 31 = packed.toNat%32 := by
    rw [field]
    exact Nat.and_two_pow_sub_one_eq_mod _ 5
  dsimp only
  rw [width,size,total,high,low,sum]
  have := packed.toNat_lt
  simp only [rv, add]
  omega

private theorem chainShape.frame (frame : Frame domain v w pc m) :
    Frame domain v (chainShape rv w) pc m := by
  unfold chainShape
  iterate 8 refine Frame.put ?_ _ _ (by decide)
  exact frame

private theorem ChainFeeCode.roundCount (code : ChainFeeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+170) w m)
    (machine : w 9 = v 10)
    (data : PolicyOp.VerifyMachine domain v m work)
    (index : w 19 = first) (endAt : w 16 = stop.toNat) (ordered : first ≤ stop.toNat) :
    let pool := readLE m 8 (v 10+352)
    Link.AtPC text domain s (fuel+3) (start+173) (put (put w 10 pool) 21 (stop.toNat-first)) m := by
  let pool := readLE m 8 (v 10+352)
  have amount : rv.subWord (w 16) (w 19) = stop.toNat-first := by
    have := stop.toNat_lt
    rw [index,endAt]
    simp only [rv,subw,sx]
    split <;> omega
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.rounds,machine,show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega))
    (rfl : readLE m 8 (v 10+352) = pool) ?_
  dsimp only
  rw [if_neg (show pool ≠ 0 from data.packed),amount]
  exact Link.Reaches.tail _ _ _ _

theorem ChainFeeCode.validate (code : ChainFeeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+157) w m)
    (active : Active domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (field : w 10 = packed.toNat) (index : w 19 = first) (count : w 12 = n)
    (sum : w 11 = pre) (room : pre ≤ 520*64)
    (seedLen : readLE m 8 (base v+40) = len) (last : readLE m 1 (base v+104) = stop.toNat) :
    let width := 1+packed.toNat/32
    let size := 1+packed.toNat%32
    if pre+width+size ≤ 1024 ∧ len = size ∧ first ≤ stop.toNat then
      ∃ u k, ChainArgs domain v u pc m n first stop.toNat width size (pre+width+size) ∧
        u 12 = n ∧ Link.AtPC text domain s k (start+173) u m
    else PolicyOp.Answer text domain s v pc m false := by
  let width := 1+packed.toNat/32
  let size := 1+packed.toNat%32
  let total := pre+width+size
  let t := chainShape rv w
  have live := chainShape.frame active.toFrame
  have := active.stack.top
  have := active.stack.fits 2
  obtain ⟨hi,lo,bytes⟩ := chainShape.values field sum room
  have test := code.shape rv w
  dsimp only at test ⊢
  rw [show chainShape rv w 14 = 1024 from rfl,bytes] at test
  by_cases small : total ≤ 1024
  case neg =>
    rw [if_pos (Nat.lt_of_not_ge small)] at test
    rw [if_neg (fun h => small h.1)]
    exact live.answer layout image (hit.then_tail image (by decide) test) rfl
  rw [if_neg (Nat.not_lt_of_ge small)] at test
  have next := hit.then_tail image (by decide) test
  let r := put t 14 len
  have checked : Link.AtPC text domain s (fuel+9+2)
      (if len ≠ size then start+354 else start+168) r m := by
    apply next.then_segment image (by decide)
    rw [code.seed,live.sp,show rv.plus (base v) 40 = base v+40 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) seedLen ?_
    dsimp only
    rw [lo]
    change Link.Reaches domain (if len ≠ size then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Frame domain v r pc m := live.put 14 len (by decide)
  by_cases fits : len = size
  case neg =>
    rw [if_pos fits] at checked
    rw [if_neg (fun h => fits h.2.1)]
    exact held.answer layout image checked rfl
  rw [if_neg (fun ne => ne fits)] at checked
  let q := put r 16 stop.toNat
  have stopRead : Link.AtPC text domain s (fuel+9+2+2)
      (if stop.toNat < first then start+353 else start+170) q m := by
    apply checked.then_segment image (by decide)
    rw [code.stop,held.sp,show rv.plus (base v) 104 = base v+104 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => held.stack.mapped i (by omega) (by omega)) last ?_
    dsimp only
    rw [show r 19 = first from index]
    split <;> exact Link.Reaches.tail _ _ _ _
  have current : Frame domain v q pc m := held.put 16 stop.toNat (by decide)
  by_cases order : first ≤ stop.toNat
  case neg =>
    rw [if_pos (Nat.lt_of_not_ge order)] at stopRead
    rw [if_neg (fun h => order h.2.2)]
    exact current.abort layout image stopRead
  rw [if_neg (Nat.not_lt_of_ge order)] at stopRead
  rw [if_pos ⟨small,fits,order⟩]
  have ready := code.roundCount image stopRead active.machine data index rfl order
  let pool := readLE m 8 (v 10+352)
  have frame := (current.put 10 pool (by decide)).put 21 (stop.toNat-first) (by decide)
  exact ⟨_,_,⟨frame,active.machine,active.dst,hi,lo,index,rfl,rfl,bytes,fun _ => count⟩,
    count,ready⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
