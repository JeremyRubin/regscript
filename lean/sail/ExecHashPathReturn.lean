import ExecHashWrite
import WalkExecAllHashCounters

/-! An empty PATH reloads its current node. The last parent instead
  leaves the result pointer in a2. Both routes update the activity
  counters with the saved block count before entering the writer. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open WalkBatch.Preflight

def pathTotals (op : Alu) (w : Registers) (calls prior leaf blocks : Nat) :=
  let t := put (put w 11 (op.signed 32 calls)) 13 (op.signed 32 prior)
  let t := put (put t 10 leaf) 10 (op.plus (w 20) leaf)
  let t := put (put t 11 (op.plus (t 10) (t 11))) 10 blocks
  put t 10 (op.plus (t 13) blocks)

structure PathReturnCode (code : List Insn) (start : Nat) : Prop where
  current : ∀ op w, runSegment code op 2 (start+501) w =
    .read 8 (op.plus (w 2) 104) fun p =>
    .read 8 (op.plus (w 2) 112) fun n =>
      .tail (address (start+503)) (put (put w 12 p) 18 n)
  totals : ∀ op w, runSegment code op 9 (start+503) w =
    .read 4 (op.plus (w 9) 28) fun calls =>
    .read 4 (op.plus (w 9) 32) fun prior =>
    .read 8 (op.plus (w 2) 16) fun leaf =>
    .read 8 (op.plus (w 2) 24) fun blocks =>
      let t := pathTotals op w calls prior leaf blocks
      .write 4 (op.plus (w 9) 28) (op.low (t 11)) <|
      .write 4 (op.plus (w 9) 32) (op.low (t 10)) <|
        .tail (address (start+512)) t

variable {domain : Nat → Prop} {text : List Nat} {v w : Registers} {s : Cpu} {m : RAM}
  {pc fuel start writer p depth leaf blocks : Nat} {xs : Bytes}

theorem PathReturnCode.result (code : PathReturnCode (loadLinked text 0) start)
    (write : WriteCode (loadLinked text 0) start)
    (target : Replay.callTarget (loadLinked text 0) (start+266) = some (address writer))
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+503) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (levels : w 20 = depth) (source : w 12 = p) (len : w 18 = xs.length)
    (leafWord : readLE m 8 (base v+16) = leaf) (blocksWord : readLE m 8 (base v+24) = blocks)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 360 (v 10))
    (limit : depth ≤ 127) (flag : leaf ≤ 1) (value : SourceOp.Borrow domain m p xs)
    (clear : depth+leaf = 0 ∧ blocks = 0 ∨ p+xs.length ≤ v 10+28 ∨ v 10+36 ≤ p) :
    ∃ u, Write text domain s v u pc writer (start+268)
      (hashReceipt v m (depth+leaf) blocks) p xs := by
  let t := pathTotals rv w (readLE m 4 (v 10+28)) (readLE m 4 (v 10+32)) leaf blocks
  have held : Preserved w t := by
    unfold t pathTotals
    iterate 6 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have calls : rv.low (t 11) = addCounter m (v 10+28) (depth+leaf) := by
    change rv.low (rv.plus (rv.plus (w 20) leaf) (rv.signed 32 (readLE m 4 (v 10+28)))) = _
    rw [levels, hashReceipt.pathCalls limit flag, addCounter.wordRight]
  have amount : rv.low (t 10) = addCounter m (v 10+32) blocks := addCounter.word _ _ _
  have top := frame.stack.top
  have step : Link.AtPC text domain s (fuel+9) (start+512) t
      (hashReceipt v m (depth+leaf) blocks) := by
    apply hit.then_segment image (by decide)
    rw [code.totals, machine, frame.sp,
      show rv.plus (v 10) 28 = v 10+28 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 32 = v 10+32 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) leafWord ?_
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) blocksWord ?_
    exact Link.Reaches.store calls (.store amount (.tail _ _ _ _))
  refine write.prepare target image step
    (frame.keep held (fun i _ hi => hashReceipt.outside _ _ _ _ i (by omega)))
    machine dst source len ?_
  rcases clear with ⟨none, zero⟩ | away
  · rw [none, zero, hashReceipt.zero]
    exact value
  exact value.keep fun i lo hi => hashReceipt.outside _ _ _ _ i (by omega)

theorem PathReturnCode.last (code : PathReturnCode (loadLinked text 0) start)
    (write : WriteCode (loadLinked text 0) start)
    (target : Replay.callTarget (loadLinked text 0) (start+266) = some (address writer))
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+501) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (levels : w 20 = depth) (source : readLE m 8 (base v+104) = p)
    (len : readLE m 8 (base v+112) = xs.length)
    (leafWord : readLE m 8 (base v+16) = leaf) (blocksWord : readLE m 8 (base v+24) = blocks)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 360 (v 10))
    (limit : depth ≤ 127) (flag : leaf ≤ 1) (value : SourceOp.Borrow domain m p xs)
    (clear : depth+leaf = 0 ∧ blocks = 0 ∨ p+xs.length ≤ v 10+28 ∨ v 10+36 ≤ p) :
    ∃ u, Write text domain s v u pc writer (start+268)
      (hashReceipt v m (depth+leaf) blocks) p xs := by
  let t := put (put w 12 p) 18 xs.length
  have top := frame.stack.top
  have fits := frame.stack.fits 2
  have step : Link.AtPC text domain s (fuel+2) (start+503) t m := by
    apply hit.then_segment image (by decide)
    rw [code.current, frame.sp,
      show rv.plus (base v) 104 = base v+104 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 112 = base v+112 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) source ?_
    exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) len
      (.tail _ _ _ _)
  exact code.result write target image step
    ((frame.put 12 p (by decide)).put 18 xs.length (by decide)) machine dst levels rfl rfl
    leafWord blocksWord above room mapped limit flag value clear

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
