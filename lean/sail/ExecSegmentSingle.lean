import ExecSegmentSingleCode
import ExecSegmentSelect
import ExecSegmentChargeMath
import ExecPolicySizeTail
import SourceReturn

/-! Check the capacity before entering rs_source, then inspect the
  status and advance the output pointer on success. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {text : List Nat} {pc start source fuel i n : Nat} {sel : UInt8}

structure SingleCall (domain : Nat → Prop) (v t : Registers) (pc start i n : Nat)
    (sel : UInt8) (m : RAM) : Prop where
  live : Live domain v t pc m i n
  abi : SourceOp.Args t (start+116) sel
  machine : t 10 = v 10
  dest : t 12 = v 12+16*n

theorem SingleCode.enter (code : SingleCode (loadLinked text 0) start source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+110) w m)
    (live : Live domain v w pc m i n) (tag : w 11 = sel.toNat)
    (small : n ≤ 64) (room : v 10+352 ≤ 2^64) (area : v 12+1024 ≤ 2^64) :
    if n < 64 then
      ∃ t k, SingleCall domain v t pc start i n sel m ∧ Link.AtPC text domain s k source t m
    else PolicyOp.Answer text domain s v pc m false := by
  have full := code.full w
  rw [live.total, live.limit] at full
  by_cases ok : n < 64
  · rw [if_pos ok]
    rw [if_neg (Nat.ne_of_lt ok)] at full
    have next := (hit.then_tail image (by decide) full).then_tail image (by decide) (code.args rv _)
    have call := next.then_tail image (by decide) (RV64.Replay.direct_call code.call _)
    let t := put (sourceArgs rv w) 1 (address (start+116))
    have arg : t 10 = v 10 := by
      change rv.plus (w 8) 0 = _
      rw [live.machine]; exact Nat.mod_eq_of_lt (by omega)
    have out : t 12 = v 12+16*n := by
      have shift : rv.left n 4 = 16*n :=
        (show ∀ j : Fin 64, rv.left j.val 4 = 16*j.val by decide +kernel) ⟨n, ok⟩
      change rv.plus (w 19) (rv.left (w 21) 4) = _
      rw [live.parts, live.total, shift]
      exact Nat.mod_eq_of_lt (by omega)
    have saved : Frame domain v t pc m := by
      unfold t sourceArgs
      iterate 4 refine Frame.put ?_ _ _ (by decide)
      exact live.toFrame
    have fits : address (start+116) < 2^64 := by
      change t 1 < 2^64
      exact PolicyOp.Size.AtWord.fits call live.stack.fits (fun j far =>
        saved.fixed j (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)) 1
    refine ⟨t, _, ⟨?_, ⟨rfl, fits, tag, by rw [arg]; exact room, by rw [out]; omega⟩, arg, out⟩, call⟩
    exact ⟨saved, live.machine, live.dest, live.count, live.parts, live.reader, live.first,
      live.next, live.index, live.total, live.cutoff, live.limit⟩
  rw [if_neg ok]
  rw [if_pos (show n = 64 by omega)] at full
  exact live.toFrame.abort layout image (hit.then_tail image (by decide) full)

theorem SingleCode.resume {ok : Bool}
    (code : SingleCode (loadLinked text 0) start source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (call : SingleCall domain v t pc start i n sel m)
    (answer : SourceOp.Back text domain s t (start+116) ok.toNat a)
    (kept : ∀ k, base v ≤ k → k < v 2 → a k = m k) (space : n < 64) :
    if ok then ∃ w k, Live domain v w pc a i (n+1) ∧ Link.AtPC text domain s k (start+38) w a
    else PolicyOp.Answer text domain s v pc a false := by
  obtain ⟨_, u, regs, bit, hit⟩ := answer
  have live := call.live.keep regs kept
  have test := code.test u
  rw [bit] at test
  cases ok
  · rw [if_neg (by decide)] at test
    exact live.toFrame.answer layout image
      ((hit.then_tail image (by decide) test).then_tail image (by decide) (code.failed rv _)) bit
  rw [if_pos (by decide)] at test
  have done := (hit.then_tail image (by decide) test).then_tail image (by decide) (code.advance rv _)
  have total : rv.plus (u 21) 1 = n+1 := by
    rw [live.total]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨_, _, ⟨live.toFrame.put 21 _ (by decide), live.machine, live.dest, live.count, live.parts,
    live.reader, live.first, live.next, live.index, total, live.cutoff, live.limit⟩, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
