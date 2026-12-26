import ExecHashChainDispatch
import ExecHashWrite
import ExecHashCounters

/-! The external CHAIN call and its fallback join at +378. The two
  activity words count all rounds only after successful completion.
  The output remains in the stack buffer while the counters wrap. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier WalkBatch.Preflight

def chainTotals (op : Alu) (w : Registers) (calls blocks : Nat) :=
  let t := put (put w 10 (op.signed 32 calls)) 11 (op.signed 32 blocks)
  let t := put t 12 (op.mul (w 20) (w 21))
  put (put t 10 (op.plus (t 10) (w 20))) 11 (op.plus (t 11) (t 12))

structure ChainReturnCode (code : List Insn) (start : Nat) : Prop where
  external : ReadCheck code (start+314) (start+288)
  join : ∀ w, runSegment code rv 1 (start+315) w = .tail (address (start+325)) w
  internal : ReadCheck code (start+324) (start+288)
  totals : ∀ op w, runSegment code op 8 (start+325) w =
    .read 4 (op.plus (w 9) 28) fun calls =>
    .read 4 (op.plus (w 9) 32) fun blocks =>
      let t := chainTotals op w calls blocks
      .write 4 (op.plus (w 9) 28) (op.low (t 10)) <|
      .write 4 (op.plus (w 9) 32) (op.low (t 11)) <|
        .tail (address (start+333)) (put t 12 (op.plus (w 2) 152))

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers} {s : Cpu} {m a : RAM}
  {pc fuel start writer ret p n first stop width size rounds total : Nat}
  {ok : Bool} {xs : Bytes}

private theorem ChainReturnCode.record (code : ChainReturnCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+325) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (len : w 18 = size) (count : w 20 = rounds) (amount : w 21 = VM.blocks total)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 352 (v 10))
    (limit : total ≤ 1024) (bound : rounds ≤ 255) :
    let a := hashReceipt v m rounds (rounds * VM.blocks total)
    ∃ u, Frame domain v u pc a ∧ u 9 = v 10 ∧ u 8 = v 13 ∧
      u 12 = base v+152 ∧ u 18 = size ∧ Link.AtPC text domain s (fuel+8) (start+333) u a := by
  let t := chainTotals rv w (readLE m 4 (v 10+28)) (readLE m 4 (v 10+32))
  let u := put t 12 (rv.plus (w 2) 152)
  have held : Preserved w u := by
    unfold u t chainTotals
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have top := frame.stack.top
  have output : rv.plus (w 2) 152 = base v+152 := by
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨u, frame.keep held (fun i _ hi => hashReceipt.outside _ _ _ _ i (by omega)),
    machine, dst, output, len, ?_⟩
  have calls : rv.low (t 10) = addCounter m (v 10+28) rounds := by
    rw [← count]
    exact addCounter.word _ _ _
  have blocks : rv.low (t 11) = addCounter m (v 10+32) (rounds * VM.blocks total) := by
    change rv.low (rv.plus (rv.signed 32 (readLE m 4 (v 10+32)))
      (rv.mul (w 20) (w 21))) = _
    have mul : rv.mul rounds (VM.blocks total) = rounds * VM.blocks total := by
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul bound (show VM.blocks total ≤ 17 by unfold VM.blocks; omega)) (by decide))
    rw [count, amount, mul, addCounter.word]
  apply hit.then_segment image (by decide)
  rw [code.totals, machine,
    show rv.plus (v 10) 28 = v 10+28 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 32 = v 10+32 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
  exact Link.Reaches.store calls (.store blocks (.tail _ _ _ _))

private theorem ChainReturnCode.resume (code : ChainReturnCode (loadLinked text 0) start)
    (image : Link.Image text)
    (back : (Ready s t (ptr (start+314)) ∧ Covers s a domain) ∨
      ∃ k, Link.AtPC text domain s k (start+324) t a) :
    ∃ k, Link.AtPC text domain s k (if t 10 = 0 then start+288 else start+325) t a := by
  rcases back with ⟨ready, ram⟩ | ⟨fuel, hit⟩
  · have checked : Link.AtPC text domain s 1
        (if t 10 = 0 then start+288 else start+315) t a := by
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
    (target : Replay.callTarget (loadLinked text 0) (start+250) = some (address writer))
    (image : Link.Image text) (req : ChainRequest domain v w pc m ret p n first stop width size total)
    (back : ret = start+314 ∧ Ready s t (ptr (start+314)) ∧ Covers s a domain ∨
      ret = start+324 ∧ ∃ k, Link.AtPC text domain s k (start+324) t a)
    (held : Restores w t) (same : ∀ i, base v+1224 ≤ i → i < v 2 → a i = m i)
    (status : t 10 = ok.toNat)
    (value : ok = true → xs.length = size ∧ SourceOp.Borrow domain a (base v+152) xs)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 352 (v 10))
    (limit : total ≤ 1024) (endBound : stop ≤ 255) (sizeBound : size ≤ 32) :
    if ok then
      ∃ u, Write text domain s v u pc writer (start+252)
        (hashReceipt v a (stop-first) ((stop-first) * VM.blocks total)) (base v+152) xs
    else PolicyOp.Answer text domain s v pc a false := by
  have frame := req.toFrame.resume held same
  obtain ⟨_, joined⟩ := code.resume image (back.imp And.right And.right)
  cases ok
  · rw [if_pos (show t 10 = 0 from status)] at joined
    exact frame.answer layout image joined status
  rw [status, if_neg (by decide)] at joined
  obtain ⟨_, live, machine, dst, source, len, call⟩ := code.record image joined frame
    ((held 9 (by decide) rfl).trans req.machine) ((held 8 (by decide) rfl).trans req.dst)
    ((held 18 (by decide) rfl).trans req.outputSize) ((held 20 (by decide) rfl).trans req.rounds)
    ((held 21 (by decide) rfl).trans req.blocks) above room mapped limit (by omega)
  obtain ⟨length, output⟩ := value rfl
  have := req.stack.top
  exact write.prepare target image call live machine dst source (len.trans length.symm)
    (output.keep fun i _ hi => hashReceipt.outside _ _ _ _ i (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
