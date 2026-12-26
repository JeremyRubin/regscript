import ExecHashChainFeeCode

/-! The packed CHAIN price includes one setup and the prefix
  rereads after the first round. The comparison mask saturates
  rounds minus one at zero. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM} {text : List Nat}
  {pc start fuel pre n first stop width size total : Nat}

theorem ChainArgs.keep (args : ChainArgs domain v w pc m n first stop width size total)
    (held : Preserved w t) (count : t 12 = w 12) (last : t 16 = w 16) (wide : t 17 = w 17)
    (same : ∀ i, base v+1224 ≤ i → i < v 2 → a i = m i) :
    ChainArgs domain v t pc a n first stop width size total :=
  ⟨args.toFrame.keep held same, (held 9 rfl).trans args.machine, (held 8 rfl).trans args.dst,
    wide.trans args.width, (held 18 rfl).trans args.size, (held 19 rfl).trans args.first,
    last.trans args.stop, (held 20 rfl).trans args.rounds, (held 21 rfl).trans args.blocks,
    fun h => count.trans (args.count h)⟩

private def lowWord (op : Alu) (x : Nat) := op.right (op.left x 32) 32

private theorem lowWord.small {x : Nat} (bound : x ≤ 255) : lowWord rv x = x := by
  change ((x <<< 32)%2^64) >>> 32 = x
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private def rereads (op : Alu) (rounds : Nat) :=
  let pred := op.addWord rounds (2^64-1)
  let mask := op.plus (op.ltU rounds pred) (2^64-1)
  lowWord op (op.mask mask pred)

private theorem rereads.eq {r : Nat} (bound : r ≤ 255) : rereads rv r = r-1 := by
  by_cases empty : r = 0
  · subst r
    decide
  have pred : rv.addWord r (2^64-1) = r-1 := by
    simp only [rv,addw,sx]
    split <;> omega
  have small : rv.ltU r (r-1) = 0 := if_neg (by omega)
  have mask : rv.mask (rv.plus 0 (2^64-1)) (r-1) = r-1 := by
    change (2^64-1) &&& (r-1) = _
    rw [Nat.and_comm]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  rw [rereads,pred,small,mask,lowWord.small (by omega)]

private def chainAmount (op : Alu) (total parts rounds : Nat) :=
  let padded := op.right (op.plus total 72) 6
  let blocks := op.mul padded (lowWord op rounds)
  let setup := op.right (op.plus parts 9) 3
  let extra := op.right (op.plus (op.mul parts (rereads op rounds)) 7) 3
  op.plus (op.plus (op.plus setup blocks) extra) 1

private theorem chainAmount.eq {rounds : Nat} (bound : rounds ≤ 255)
    (count : n ≤ 62) (room : pre+width+size ≤ 1024) :
    chainAmount rv (pre+width+size) n rounds = Compute.chain pre n width size rounds := by
  have times : n * (rounds-1) ≤ 62*255 := Nat.mul_le_mul count (by omega)
  have chunks : Compute.blocks (pre+width+size) ≤ 17 := by unfold Compute.blocks; omega
  have product := Nat.mul_le_mul chunks bound
  have blocks : rv.right (rv.plus (pre+width+size) 72) 6 = Compute.blocks (pre+width+size) := by
    rw [show rv.plus (pre+width+size) 72 = pre+width+size+72 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.shiftRight_eq_div_pow _ _
  rw [chainAmount,blocks,lowWord.small bound,rereads.eq bound,Compute.chain,
    Nat.mul_comm rounds, Nat.mul_comm (rounds-1)]
  simp only [rv,add,mul,Nat.shiftRight_eq_div_pow]
  omega

private theorem chainBlocks.frame (op : Alu) (frame : Frame domain v w pc m) :
    Frame domain v (chainBlocks op w) pc m := by
  unfold chainBlocks
  iterate 10 refine Frame.put ?_ _ _ (by decide)
  exact frame

private theorem chainPrice.keep (op : Alu) (w : Registers) (left : Nat) :
    Preserved w (chainPrice op w left) := by
  unfold chainPrice
  iterate 9 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

theorem ChainFeeCode.compute {work : CSource.Charge.Work}
    (code : ChainFeeCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+178) w m)
    (args : ChainShape domain v w pc m n first stop width size (pre+width+size))
    (data : PolicyOp.VerifyMachine domain v m work)
    (number : w 12 = n) (count : n ≤ 62) (room : pre+width+size ≤ 1024) (last : stop ≤ 255) :
    ∃ u, ChainArgs domain v u pc m n first stop width size (pre+width+size) ∧
      u 11 = Compute.chain pre n width size (stop-first) ∧ u 10 = work.remaining.toNat ∧
      Link.AtPC text domain s (fuel+20) (start+198) u m := by
  let b := chainBlocks rv w
  let t := chainPrice rv b work.remaining.toNat
  have next := hit.then_tail image (by decide) (code.blocks rv w)
  have priced : Link.AtPC text domain s (fuel+20) (start+198) t m := by
    have := data.room
    apply next.then_segment (k := 10) image (by decide)
    rw [code.price, show chainBlocks rv w 9 = v 10 from args.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.left
      (.tail _ _ _ _)
  have held := chainPrice.keep rv b work.remaining.toNat
  have frame : Frame domain v t pc m := (chainBlocks.frame rv args.toFrame).keep held (fun _ _ _ => rfl)
  have field (op : Alu) :
      chainPrice op (chainBlocks op w) work.remaining.toNat 11 =
        chainAmount op (w 11) (w 12) (w 20) ∧
      chainBlocks op w 21 = op.right (op.plus (w 11) 72) 6 := ⟨rfl,rfl⟩
  obtain ⟨fee,blocks⟩ := field rv
  have perRound : b 21 = VM.blocks (pre+width+size) := by
    unfold b
    rw [blocks, args.total, show rv.plus (pre+width+size) 72 = pre+width+size+72 from
      Nat.mod_eq_of_lt (by omega)]
    exact Nat.shiftRight_eq_div_pow _ _
  have registers (op : Alu) :
      let y := chainPrice op (chainBlocks op w) work.remaining.toNat
      y 9 = w 9 ∧ y 8 = w 8 ∧ y 17 = w 17 ∧ y 18 = w 18 ∧ y 19 = w 19 ∧
      y 16 = w 16 ∧ y 20 = w 20 ∧ y 21 = chainBlocks op w 21 ∧ y 12 = w 12 ∧
      y 10 = work.remaining.toNat := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,c,d,e,f,g,h,i,j,k⟩ := registers rv
  refine ⟨t, ⟨frame,a.trans args.machine,c.trans args.dst,d.trans args.width,e.trans args.size,
    f.trans args.first,g.trans args.stop,h.trans args.rounds,i.trans perRound,
    fun _ => j.trans number⟩,fee.trans ?_,k,priced⟩
  rw [args.total,number,args.rounds]
  exact chainAmount.eq (by omega) count room

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
