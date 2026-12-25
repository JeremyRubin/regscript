import ExecHashChainDispatch
import ExecHashWrite
import WalkExecAllHashCounters

/-! The external CHAIN call and its fallback join at +378. The two
  activity words count all rounds only after successful completion.
  The output remains in the stack buffer while the counters wrap. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier WalkBatch.Preflight

def chainTotals (op : Alu) (w : Registers) (calls blocks : Nat) :=
  let padded := op.plus (w 20) 72
  let t := put (put (put w 10 padded) 11 (op.signed 32 calls)) 12 (op.signed 32 blocks)
  let t := put t 10 (op.right padded 6)
  let t := put (put t 10 (op.mul (w 21) (t 10))) 11 (op.plus (t 11) (w 21))
  put t 10 (op.plus (t 12) (t 10))

structure ChainReturnCode (code : List Insn) (start : Nat) : Prop where
  external : ReadCheck code (start+344) (start+354)
  join : ∀ w, runSegment code rv 1 (start+345) w = .tail (address (start+378)) w
  internal : ReadCheck code (start+377) (start+354)
  totals : ∀ op w, runSegment code op 11 (start+378) w =
    .read 4 (op.plus (w 9) 28) fun calls =>
    .read 4 (op.plus (w 9) 32) fun blocks =>
      let t := chainTotals op w calls blocks
      .write 4 (op.plus (w 9) 28) (op.low (t 11)) <|
      .write 4 (op.plus (w 9) 32) (op.low (t 10)) <|
        .tail (address (start+512)) (put t 12 (op.plus (w 2) 136))

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers} {s : Cpu} {m a : RAM}
  {pc fuel start writer ret p n first stop width size rounds total : Nat}
  {ok : Bool} {xs : Bytes}

private theorem ChainReturnCode.record (code : ChainReturnCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+378) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (len : w 18 = size) (count : w 21 = rounds) (amount : w 20 = total)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 360 (v 10))
    (limit : total ≤ 1024) (bound : rounds ≤ 255) :
    let a := hashReceipt v m rounds (rounds * VM.blocks total)
    ∃ u, Frame domain v u pc a ∧ u 9 = v 10 ∧ u 8 = v 13 ∧
      u 12 = base v+136 ∧ u 18 = size ∧ Link.AtPC text domain s (fuel+11) (start+512) u a := by
  let t := chainTotals rv w (readLE m 4 (v 10+28)) (readLE m 4 (v 10+32))
  let u := put t 12 (rv.plus (w 2) 136)
  have held : Preserved w u := by
    unfold u t chainTotals
    iterate 7 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have top := frame.stack.top
  have output : rv.plus (w 2) 136 = base v+136 := by
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨u, frame.keep held (fun i _ hi => hashReceipt.outside _ _ _ _ i (by omega)),
    machine, dst, output, len, ?_⟩
  have calls : rv.low (t 11) = addCounter m (v 10+28) rounds := by
    rw [← count]
    exact addCounter.word _ _ _
  have blocks : rv.low (t 10) = addCounter m (v 10+32) (rounds * VM.blocks total) := by
    change rv.low (rv.plus (rv.signed 32 (readLE m 4 (v 10+32)))
      (rv.mul (w 21) (rv.right (rv.plus (w 20) 72) 6))) = _
    rw [count, amount, hashReceipt.chainBlocks limit bound, addCounter.word]
  apply hit.then_segment image (by decide)
  rw [code.totals, machine,
    show rv.plus (v 10) 28 = v 10+28 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 32 = v 10+32 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
  exact Link.Reaches.store calls (.store blocks (.tail _ _ _ _))

private theorem ChainReturnCode.resume (code : ChainReturnCode (loadLinked text 0) start)
    (image : Link.Image text)
    (back : (Ready s t (ptr (start+344)) ∧ Covers s a domain) ∨
      ∃ k, Link.AtPC text domain s k (start+377) t a) :
    ∃ k, Link.AtPC text domain s k (if t 10 = 0 then start+354 else start+378) t a := by
  rcases back with ⟨ready, ram⟩ | ⟨fuel, hit⟩
  · have checked : Link.AtPC text domain s 1
        (if t 10 = 0 then start+354 else start+345) t a := by
      apply image.segment (by decide) ready ram
      rw [code.external.test]
      split <;> exact Link.Reaches.tail _ _ _ _
    split <;> rename_i zero
    · rw [if_pos zero] at checked
      exact ⟨_, checked⟩
    rw [if_neg zero] at checked
    exact ⟨_, checked.then_tail image (by decide) (code.join t)⟩
  apply Exists.intro (fuel+1)
  apply hit.then_segment image (by decide)
  rw [code.internal.test]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem ChainReturnCode.result (code : ChainReturnCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (write : WriteCode (loadLinked text 0) start)
    (target : Replay.callTarget (loadLinked text 0) (start+266) = some (address writer))
    (image : Link.Image text) (req : ChainRequest domain v w pc m ret p n first stop width size total)
    (back : ret = start+344 ∧ Ready s t (ptr (start+344)) ∧ Covers s a domain ∨
      ret = start+377 ∧ ∃ k, Link.AtPC text domain s k (start+377) t a)
    (held : Restores w t) (same : ∀ i, base v+1208 ≤ i → i < v 2 → a i = m i)
    (status : t 10 = ok.toNat)
    (value : ok = true → xs.length = size ∧ SourceOp.Borrow domain a (base v+136) xs)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 360 (v 10))
    (limit : total ≤ 1024) (endBound : stop ≤ 255) (sizeBound : size ≤ 32) :
    if ok then
      ∃ u, Write text domain s v u pc writer (start+268)
        (hashReceipt v a (stop-first) ((stop-first) * VM.blocks total)) (base v+136) xs
    else PolicyOp.Answer text domain s v pc a false := by
  have frame := req.toFrame.resume held same
  obtain ⟨_, joined⟩ := code.resume image (back.imp And.right And.right)
  cases ok
  · rw [if_pos (show t 10 = 0 from status)] at joined
    exact frame.answer layout image joined status
  rw [status, if_neg (by decide)] at joined
  obtain ⟨_, live, machine, dst, source, len, call⟩ := code.record image joined frame
    ((held 9 (by decide) rfl).trans req.machine) ((held 8 (by decide) rfl).trans req.dst)
    ((held 18 (by decide) rfl).trans req.outputSize) ((held 21 (by decide) rfl).trans req.rounds)
    ((held 20 (by decide) rfl).trans req.total) above room mapped limit (by omega)
  obtain ⟨length, output⟩ := value rfl
  have := req.stack.top
  exact write.prepare target image call live machine dst source (len.trans length.symm)
    (output.keep fun i _ hi => hashReceipt.outside _ _ _ _ i (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
