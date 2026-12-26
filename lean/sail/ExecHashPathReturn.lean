import ExecHashWrite
import ExecHashPathHeader

/-! An empty PATH reloads its current node. The last parent instead
  leaves the result pointer in a2. Both routes update the activity
  counters with the saved block count before entering the writer. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open WalkBatch.Preflight

def pathTotals (op : Alu) (w : Registers) (calls prior leaf rate pad n : Nat) :=
  let parents := op.mul rate (w 20)
  let short := op.minus pad (w 18)
  let blocks := op.right short 6
  let t := put (put (put w 10 rate) 11 parents) 10 pad
  let t := put (put (put t 10 short) 14 (op.signed 32 calls)) 15 (op.signed 32 prior)
  let t := put (put (put t 16 blocks) 10 leaf) 10 (op.mul blocks leaf)
  let amount := op.plus (op.mul blocks leaf) parents
  let t := put (put t 11 amount) 10 n
  put (put t 10 (op.plus (op.signed 32 calls) n)) 11 (op.plus (op.signed 32 prior) amount)

structure PathReturnCode (code : List Insn) (start : Nat) : Prop where
  current : ∀ op w, runSegment code op 2 (start+450) w =
    .read 8 (op.plus (w 2) 120) fun p =>
    .read 8 (op.plus (w 2) 128) fun n =>
      .tail (address (start+452)) (put (put w 12 p) 13 n)
  totals : ∀ op w, runSegment code op 16 (start+452) w =
    .read 8 (op.plus (w 2) 16) fun rate =>
    .read 8 (op.plus (w 2) 24) fun pad =>
    .read 4 (op.plus (w 9) 28) fun calls =>
    .read 4 (op.plus (w 9) 32) fun prior =>
    .read 8 (op.plus (w 2) 32) fun leaf =>
    .read 8 (op.plus (w 2) 40) fun n =>
      let t := pathTotals op w calls prior leaf rate pad n
      .write 4 (op.plus (w 9) 28) (op.low (t 10)) <|
      .write 4 (op.plus (w 9) 32) (op.low (t 11)) <|
        .tail (address (start+248)) t
  enter : ∀ op w, runSegment code op 2 (start+248) w =
    .tail (address (start+250)) (put (put w 10 (op.plus (w 9) 0)) 11 (op.plus (w 8) 0))

variable {domain : Nat → Prop} {text : List Nat} {v w : Registers} {s : Cpu} {m : RAM}
  {pc fuel start writer p depth leaf blocks total : Nat} {xs : Bytes}

private theorem pathTotals.values (op : Alu) (w : Registers)
    (calls prior leaf rate pad n : Nat) :
    let t := pathTotals op w calls prior leaf rate pad n
    Preserved w t ∧ t 10 = op.plus (op.signed 32 calls) n ∧
      t 11 = op.plus (op.signed 32 prior)
        (op.plus (op.mul (op.right (op.minus pad (w 18)) 6) leaf) (op.mul rate (w 20))) := by
  refine ⟨?_, rfl, rfl⟩
  unfold pathTotals
  iterate 12 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem pathCount {size : Nat} (fits : size ≤ total) (cap : total ≤ 1024)
    (limit : depth ≤ 127) (flag : leaf ≤ 1) :
    rv.plus (rv.mul (rv.right (rv.minus (total+72) size) 6) leaf)
      (rv.mul (VM.blocks total) depth) = pathBlocks total size depth leaf := by
  have cost := hashReceipt.pathBlocks fits (by omega) limit flag
  rw [hashReceipt.padding (by omega), show rv.plus total 72 = total+72 from
    Nat.mod_eq_of_lt (by omega)] at cost
  exact cost

theorem PathReturnCode.result (code : PathReturnCode (loadLinked text 0) start)
    (target : Replay.callTarget (loadLinked text 0) (start+250) = some (address writer))
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+452) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (levels : w 20 = depth) (source : w 12 = p) (len : w 13 = xs.length) (span : w 18 = xs.length)
    (saved : PathCounts v m total depth leaf)
    (sum : blocks = pathBlocks total xs.length depth leaf)
    (fits : xs.length ≤ total) (cap : total ≤ 1024)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 352 (v 10))
    (limit : depth ≤ 127) (flag : leaf ≤ 1) (value : SourceOp.Borrow domain m p xs)
    (clear : depth+leaf = 0 ∧ blocks = 0 ∨ p+xs.length ≤ v 10+28 ∨ v 10+36 ≤ p) :
    ∃ u, Write text domain s v u pc writer (start+252)
      (hashReceipt v m (depth+leaf) blocks) p xs := by
  let t := pathTotals rv w (readLE m 4 (v 10+28)) (readLE m 4 (v 10+32)) leaf
    (VM.blocks total) (total+72) (depth+leaf)
  obtain ⟨held, first, second⟩ := pathTotals.values rv w
    (readLE m 4 (v 10+28)) (readLE m 4 (v 10+32)) leaf (VM.blocks total) (total+72) (depth+leaf)
  have calls : rv.low (t 10) = addCounter m (v 10+28) (depth+leaf) :=
    (congrArg rv.low first).trans (addCounter.word _ _ _)
  have amount : rv.low (t 11) = addCounter m (v 10+32) blocks := by
    refine (congrArg rv.low second).trans ?_
    rw [span, levels, pathCount fits cap limit flag, sum]
    exact addCounter.word _ _ _
  have top := frame.stack.top
  have bound := frame.stack.fits 2
  have addr (i : Nat) (hi : i ≤ 40) : rv.plus (base v) i = base v + i :=
    Nat.mod_eq_of_lt (by omega)
  have step : Link.AtPC text domain s (fuel+16) (start+248) t
      (hashReceipt v m (depth+leaf) blocks) := by
    apply hit.then_segment image (by decide)
    rw [code.totals, machine, frame.sp,
      show rv.plus (v 10) 28 = v 10+28 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 32 = v 10+32 from Nat.mod_eq_of_lt (by omega),
      addr 16 (by decide), addr 24 (by decide), addr 32 (by decide), addr 40 (by decide)]
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) saved.blocks ?_
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) saved.padded ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) rfl ?_
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) saved.leafWord ?_
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) saved.calls ?_
    exact Link.Reaches.store calls (.store amount (.tail _ _ _ _))
  have args := step.then_tail image (by decide) (code.enter rv t)
  have call := args.then_tail image (by decide) (Replay.direct_call target _)
  refine ⟨put (put (put t 10 (rv.plus (t 9) 0)) 11 (rv.plus (t 8) 0)) 1 (address (start+252)),
    ?_,rfl,?_,?_,source,len,?_,_,call⟩
  · iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact frame.keep held (fun i _ hi => hashReceipt.outside _ _ _ _ i (by omega))
  · exact (congrArg (rv.plus · 0) machine).trans (Nat.mod_eq_of_lt (frame.stack.fits 10))
  · exact (congrArg (rv.plus · 0) dst).trans (Nat.mod_eq_of_lt (frame.stack.fits 13))
  rcases clear with ⟨none, zero⟩ | away
  · rw [none, zero, hashReceipt.zero]
    exact value
  exact value.keep fun i lo hi => hashReceipt.outside _ _ _ _ i (by omega)

theorem PathReturnCode.last (code : PathReturnCode (loadLinked text 0) start)
    (target : Replay.callTarget (loadLinked text 0) (start+250) = some (address writer))
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+450) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dst : w 8 = v 13)
    (levels : w 20 = depth) (source : readLE m 8 (base v+120) = p)
    (len : readLE m 8 (base v+128) = xs.length) (span : w 18 = xs.length)
    (saved : PathCounts v m total depth leaf)
    (sum : blocks = pathBlocks total xs.length depth leaf)
    (fits : xs.length ≤ total) (cap : total ≤ 1024)
    (above : v 2 ≤ v 10) (room : v 10+36 ≤ 2^64) (mapped : Mapped domain 352 (v 10))
    (limit : depth ≤ 127) (flag : leaf ≤ 1) (value : SourceOp.Borrow domain m p xs)
    (clear : depth+leaf = 0 ∧ blocks = 0 ∨ p+xs.length ≤ v 10+28 ∨ v 10+36 ≤ p) :
    ∃ u, Write text domain s v u pc writer (start+252)
      (hashReceipt v m (depth+leaf) blocks) p xs := by
  let t := put (put w 12 p) 13 xs.length
  have top := frame.stack.top
  have topFits := frame.stack.fits 2
  have step : Link.AtPC text domain s (fuel+2) (start+452) t m := by
    apply hit.then_segment image (by decide)
    rw [code.current, frame.sp,
      show rv.plus (base v) 120 = base v+120 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 128 = base v+128 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) source ?_
    exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) len
      (.tail _ _ _ _)
  exact code.result target image step
    ((frame.put 12 p (by decide)).put 13 xs.length (by decide)) machine dst levels rfl rfl
    span saved sum fits cap above room mapped limit flag value clear

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
