import ExecHashPathLevel
import ExecHashPathAddress
import ExecHashRoundsCounter

/-! Write the next height and the shifted index. The counter invariant
  is shared with CHAIN because PATH has at most 127 levels. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start fuel index width size depth h : Nat}

theorem PathLoopCode.prepare (code : PathLoopCode (loadLinked text 0) start)
    (addressCode : PathAddressCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+485) w m)
    (live : PathLevel domain v w pc m index width size depth h)
    (counter : Rounds.Counter m (base v+96) width)
    (low : 1 ≤ width) (high : width ≤ 8) (small : h ≤ 127) (fits : index < 2^64) :
    ∃ f u a, PathLevel domain v u pc a (index/2) width size depth h ∧
      (∀ j, j < base v+88 ∨ base v+104 ≤ j → a j = m j) ∧
      Rounds.Counter a (base v+96) width ∧
      SourceOp.Borrow domain a (base v+96) (VM.bigEndian h width) ∧
      SourceOp.Borrow domain a (base v+88) (VM.bigEndian (index/2) width) ∧
      Link.AtPC text domain s f (start+493) u a := by
  have := live.stack.top
  have := live.stack.fits 2
  let z := Rounds.setCounter m (base v+96) width h
  let t := put (put (put w 19 (index/2)) 10 (w 24)) 11 (index/2)
  have step : Link.AtPC text domain s (fuel+4) (start+489) t z := by
    apply hit.then_segment image (by decide)
    rw [code.height, live.idx, live.levelByte, live.height,
      show rv.right index 1 = index/2 from Nat.shiftRight_eq_div_pow _ _,
      show rv.plus (base v+96+(width-1)) 0 = base v+96+(width-1) from Nat.mod_eq_of_lt (by omega),
      show rv.byte h = h from Nat.mod_eq_of_lt (by omega)]
    dsimp only
    have := live.endByte
    rw [show rv.plus (w 24) 0 = w 24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (index/2) 0 = index/2 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (.tail _ _ _ _)
  have frame : Frame domain v t pc z := by
    have temp : Frame domain v w pc z :=
      live.toFrame.keep (.refl _) (fun j lo hi => store_outside _ _ _ _ _ (by omega))
    exact ((temp.put 19 _ (by decide)).put 10 _ (by decide)).put 11 _ (by decide)
  obtain ⟨_,u,a,next,regs,kept,addr,call⟩ := addressCode.level image step frame
    (width := width) (index := index/2) live.endByte rfl live.before low high
  have bytes := counter.bytes (i := h) (by omega) (by omega)
    (fun j lo hi => live.stack.mapped j (by omega) (by omega))
  have level : PathLevel domain v t pc z (index/2) width size depth h :=
    ⟨frame,live.machine,live.dst,live.len,rfl,live.levels,live.endByte,live.current,live.stop,
      live.before,live.sibling,live.height,live.levelByte⟩
  refine ⟨_,u,a,level.restore next (fun i _ _ quiet =>
    regs i (by rintro rfl; contradiction) (by rintro rfl; contradiction))
      (regs 22 (by decide) (by decide)), ?_, ?_, ?_, addr, call⟩
  · exact fun j away => (kept j (by omega)).trans (store_outside _ _ _ _ _ (by omega))
  · exact (counter.set (i := h)).keep fun j lo hi => kept j (by omega)
  exact bytes.keep fun j lo hi => kept j (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
