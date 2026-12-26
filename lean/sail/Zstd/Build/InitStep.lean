import Zstd.Build.InitRegs
import Link.Effects

namespace RegScript.RV64.SailProof.ZstdOp.Build

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {text : List Nat} {domain : Nat → Prop} {w t : Registers} {a : RAM}
  {s : Cpu} {log hi i fuel start : Nat} {freq : List Int} {f : Int}

theorem InitCode.beginLoop (code : InitCode (loadLinked text 0) start) (image : Link.Image text)
    (h : Frame domain w log freq) (hit : Link.AtPC text domain s fuel start w a) :
    ∃ t, InitRegs w t log (2^log) 0 ∧ Link.AtPC text domain s (fuel+13) (start+18) t a := by
  have enter := code.enter rv w
  dsimp only at enter
  rw [if_neg (by rw [h.count]; exact Nat.ne_of_gt h.nonempty)] at enter
  have first := hit.then_tail image (by decide) enter
  exact ⟨_,InitRegs.initial h,first.then_tail image (by decide) (code.startLoop rv _)⟩

private theorem InitCode.loadItem (code : InitCode (loadLinked text 0) start) (image : Link.Image text)
    (h : Frame domain w log freq) (p : InitRegs w t log hi i)
    (item : InitItem w a log freq hi i f)
    (hit : Link.AtPC text domain s fuel (start+18) t a) :
    Link.AtPC text domain s (fuel+2) (start+(if f = -1 then 20 else 25))
      (put t 7 (encoded f)) a := by
  have := item.slot
  have := item.bound
  have := h.src
  have mapped : Mapped domain 2 (w 12+2 * i) := fun j lo hi => h.input j (by omega) (by omega)
  have addr : rv.plus (t 6) 0 = w 12+2 * i := by
    rw [p.src]
    exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.load,addr]
  refine Link.Reaches.load mapped item.value ?_
  rw [p.sentinel]
  by_cases neg : f = -1
  · rw [if_pos neg,if_neg (by simp [encoded,neg])]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg neg,if_pos (by rw [encoded,if_neg neg]; omega)]
  exact Link.Reaches.tail _ _ _ _

private theorem InitCode.writeRare (code : InitCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Frame domain w log freq) (p : InitRegs w t log hi i)
    (item : InitItem w a log freq hi i f) (neg : f = -1)
    (hit : Link.AtPC text domain s fuel (start+20) t a) :
    Link.AtPC text domain s (fuel+5) (start+25) (rareInit rv t) (putRare w a hi i f) := by
  obtain ⟨_,addr⟩ := p.dec h (item.room neg) item.limit
  have := item.slot
  have := h.valid.cap
  have narrow : rv.byte (t 16) = i := by rw [p.index]; exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.rare,putRare,if_pos neg]
  dsimp only
  rw [addr,narrow]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

private theorem InitCode.prepare (code : InitCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Frame domain w log freq) (p : InitRegs w t log hi i)
    (item : InitItem w a log freq hi i f)
    (hit : Link.AtPC text domain s fuel (start+18) t a) :
    ∃ k r, InitRegs w r log (lower hi f) i ∧ r 7 = f.natAbs ∧
      Link.AtPC text domain s (fuel+k) (start+13) r (putRare w a hi i f) := by
  have load := code.loadItem image h p item hit
  have loaded := p.temp 7 (encoded f) (.inl rfl)
  by_cases neg : f = -1
  · rw [if_pos neg] at load
    have wrote := code.writeRare image h loaded item neg load
    have dec := (loaded.dec h (item.room neg) item.limit).1
    have sign := code.sign rv (rareInit rv (put t 7 (encoded f)))
    dsimp only at sign
    have val : rareInit rv (put t 7 (encoded f)) 7 = 65535 := by
      change encoded f = 65535
      simp [encoded,neg]
    have negative : ¬rv.signedKey (rv.left 65535 48) ≥ rv.signedKey 0 := by decide
    simp only [show ∀ (r : Registers) x, put r 28 x 28 = x from fun _ _ => rfl] at sign
    rw [if_neg (by rw [val]; exact negative)] at sign
    have minus := wrote.then_tail image (by decide) sign
    rw [lower,if_pos neg]
    exact ⟨11,_,(dec.temp 28 (rv.left (rareInit rv (put t 7 (encoded f)) 7) 48)
        (.inr rfl)).temp 7 1 (.inl rfl),by rw [neg]; rfl,
      minus.then_tail image (by decide) (code.one rv _)⟩
  rw [if_neg neg] at load
  have sign := code.sign rv (put t 7 (encoded f))
  dsimp only at sign
  have pos : rv.signedKey (rv.left (encoded f) 48) ≥ rv.signedKey 0 := by
    have := item.bound
    exact nonnegative (by rw [encoded,if_neg neg]; omega)
  simp only [show ∀ (r : Registers) x, put r 28 x 28 = x from fun _ _ => rfl,
    show put t 7 (encoded f) 7 = encoded f from rfl, if_pos pos] at sign
  rw [lower,if_neg neg,putRare,if_neg neg]
  have := item.lo
  exact ⟨4,_,loaded.temp 28 (rv.left (encoded f) 48) (.inr rfl),
    show encoded f = f.natAbs by rw [encoded,if_neg neg]; omega,
    load.then_tail image (by decide) sign⟩

theorem InitCode.step (code : InitCode (loadLinked text 0) start) (image : Link.Image text)
    (h : Frame domain w log freq) (p : InitRegs w t log hi i)
    (item : InitItem w a log freq hi i f)
    (hit : Link.AtPC text domain s fuel (start+18) t a) :
    ∃ k r, InitRegs w r log (lower hi f) (i+1) ∧
      Link.AtPC text domain s (fuel+k) (start+(if freq.length = i+1 then 29 else 18)) r
        (putInit w a hi i f) := by
  obtain ⟨k,u,ready,count,pre⟩ := code.prepare image h p item hit
  have next := ready.inc h item.slot
  have := item.bound
  have := item.lo
  have narrow : rv.half (u 7) = f.natAbs := by
    rw [count]
    exact Nat.mod_eq_of_lt (by omega)
  have := h.stackTop
  have := h.top
  have := item.slot
  have := h.valid.cap
  have addr : rv.plus (u 17) 0 = counters w + 2 * i := by
    rw [ready.dst]
    exact Nat.mod_eq_of_lt (by unfold counters; omega)
  refine ⟨k+5,_,next,?_⟩
  rw [← Nat.add_assoc]
  apply pre.then_segment image (by decide)
  rw [code.counter]
  dsimp only
  rw [addr,narrow,ready.count,h.count,next.index]
  refine Link.Reaches.store rfl ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
