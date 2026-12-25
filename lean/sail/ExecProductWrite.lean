import ExecProductFrame
import ExecProductWriteCode
import ExecPolicyArithResultMemory
import ExecPolicySizeTail

/-! Preserve the product frame across both writer calls. The high word
  is committed before the low destination can be touched. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open PolicyOp.Arith (output emit)

variable {domain : Nat → Prop} {s back : Cpu} {v w u t : Registers} {m a r : RAM}
  {text : List Nat} {pc product writer fuel ret dst total n : Nat}
  {highByte : UInt8} {xs : Bytes} {ok : Bool}

structure Write (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc writer ret : Nat) (m : RAM) (dst : Nat) (xs : Bytes) : Prop
    extends Frame domain v u pc m where
  machine : u 9 = v 10
  dest : u 8 = v 13
  fits : ∀ i, u i < 2^64
  link : u 1 = address ret
  arg : u 10 = v 10
  dst : u 11 = dst
  ptr : u 12 = base v+16
  len : u 13 = xs.length
  value : SourceOp.Borrow domain m (base v+16) xs
  hit : ∃ fuel, Link.AtPC text domain s fuel writer u m

private theorem Write.prepare {site : Nat}
    (target : Replay.callTarget (loadLinked text 0) site = some (address writer))
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site t (output (base v) m n false))
    (frame : Frame domain v t pc m) (machine : t 9 = v 10) (dest : t 8 = v 13)
    (arg : t 10 = rv.plus (t 9) 0) (index : t 11 = dst)
    (ptr : t 12 = rv.plus (t 2) 16) (len : t 13 = 8) :
    Write text domain s v (put t 1 (address (site+2))) pc writer (site+2)
      (output (base v) m n false) dst (ReleaseWords.word n) := by
  have call := hit.then_tail image (by decide) (Replay.direct_call target t)
  have held := frame.put 1 (address (site+2)) (by decide)
  have := frame.stack.top
  have := frame.stack.fits 2
  refine ⟨held.keep (.refl _) (fun _ lo _ => output.keep (by omega)),
    machine, dest, PolicyOp.Size.AtWord.fits call frame.stack.fits ?_, rfl, ?_, index, ?_,
    len.trans (by simp [ReleaseWords.word]), output.value (by omega)
      (fun k lo hi => frame.stack.mapped k (by omega) (by omega)), _, call⟩
  · intro i other
    exact held.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)
  · rw [machine] at arg
    exact arg.trans (Nat.mod_eq_of_lt (frame.stack.fits 10))
  rw [frame.sp] at ptr
  exact ptr.trans (Nat.mod_eq_of_lt (by omega : base v+16 < 2^64))

theorem WriteCode.first (code : WriteCode (loadLinked text 0) product writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (product+228) w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10) (dest : w 8 = v 13)
    (low : w 20 = total%2^64) (high : w 21 = total/2^64)
    (slot : readLE m 1 (base v+15) = highByte.toNat%16) :
    ∃ u a, Write text domain s v u pc writer (product+249) a (highByte.toNat%16)
        (ReleaseWords.word (total/2^64)) ∧ u 20 = total%2^64 ∧
      (∀ i, i < base v+16 ∨ base v+24 ≤ i → a i = m i) := by
  let t := highWriteArgs rv w (highByte.toNat%16)
  have := frame.stack.top
  have := frame.stack.fits 2
  have setup : Link.AtPC text domain s (fuel+19) (product+247) t
      (output (base v) m (total/2^64) false) := by
    apply hit.then_segment image (by decide)
    rw [code.high, frame.sp, high,
      show rv.plus (base v) 15 = base v+15 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) slot ?_
    exact emit.reaches (by omega) (Link.Reaches.tail _ _ _ _)
  have active : Frame domain v t pc m := by
    unfold t highWriteArgs
    iterate 11 refine Frame.put ?_ _ _ (by decide)
    exact frame
  exact ⟨_, _, Write.prepare code.highCall image setup active machine dest rfl rfl rfl rfl,
    low, fun _ away => output.keep away⟩

private theorem Write.returned (write : Write text domain s v u pc writer ret m dst xs)
    (held : Preserved u t) (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    Frame domain v t pc r :=
  write.toFrame.keep held (fun i lo hi => same i (by rw [write.sp]; omega) hi)

theorem WriteCode.abort (code : WriteCode (loadLinked text 0) product writer)
    (layout : Layout (loadLinked text 0) product) (image : Link.Image text)
    (write : Write text domain s v u pc writer (product+249) m dst xs)
    (result : Batch.CallResult text domain back u (product+249) r false)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    PolicyOp.Answer text domain back v pc r false := by
  obtain ⟨_, t, held, status, hit⟩ := result
  have test := code.check t
  rw [status, if_pos (by decide)] at test
  exact (write.returned held same).answer layout image (hit.then_tail image (by decide) test) status

theorem WriteCode.next (code : WriteCode (loadLinked text 0) product writer)
    (image : Link.Image text) (write : Write text domain s v u pc writer (product+249) m dst xs)
    (low : u 20 = total%2^64) (result : Batch.CallResult text domain back u (product+249) r true)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    ∃ t a, Write text domain back v t pc writer (product+271) a (v 13) (ReleaseWords.word total) ∧
      (∀ i, i < base v+16 ∨ base v+24 ≤ i → a i = r i) := by
  obtain ⟨f, w, held, status, hit⟩ := result
  have test := code.check w
  rw [status, if_neg (by decide)] at test
  have frame := write.returned held same
  have := frame.stack.top
  have := frame.stack.fits 2
  have setup : Link.AtPC text domain back (f+1+19) (product+269) (lowWriteArgs rv w)
      (output (base v) r (total%2^64) false) := by
    apply (hit.then_tail image (by decide) test).then_segment image (by decide)
    rw [code.low, frame.sp, (held 20 rfl).trans low]
    exact emit.reaches (by omega) (Link.Reaches.tail _ _ _ _)
  have active : Frame domain v (lowWriteArgs rv w) pc r := by
    unfold lowWriteArgs
    iterate 11 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have dest := (held 8 rfl).trans write.dest
  have index : lowWriteArgs rv w 11 = v 13 := by
    change rv.plus (w 8) 0 = _
    rw [dest]
    exact Nat.mod_eq_of_lt (frame.stack.fits 13)
  rw [← output.word_mod total]
  exact ⟨_, _, Write.prepare code.lowCall image setup active ((held 9 rfl).trans write.machine)
    dest rfl index rfl rfl, fun _ away => output.keep away⟩

theorem WriteCode.finish (code : WriteCode (loadLinked text 0) product writer)
    (layout : Layout (loadLinked text 0) product) (image : Link.Image text)
    (write : Write text domain s v u pc writer (product+271) m dst xs)
    (result : Batch.CallResult text domain back u (product+271) r ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → r i = m i) :
    PolicyOp.Answer text domain back v pc r ok := by
  obtain ⟨_, t, held, status, hit⟩ := result
  exact (write.returned held same).answer layout image
    (hit.then_tail image (by decide) (code.resume t)) status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
