import ZstdBlockRun
import ZstdEmitRun

/-! A resident block with one raw or RLE literal section and no
  sequences. Establish the emitter preconditions from the actual block
  stack and recover the caller after updating the output. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure LiteralInput (domain : Nat → Prop) (w : Registers) (m : RAM) (dst tag : Nat) : Prop
    extends Input domain w where
  room : 112 ≤ sp w
  emitStack : Mapped domain 112 (sp w-112)
  above : w 2 ≤ w 13
  data : w 13+24 ≤ w 11
  target : w 13+24 ≤ dst
  output : Mapped domain 24 (w 13)
  buffer : Mapped domain (w 14) dst
  bound : dst+w 14 ≤ 2^64
  small : w 14 ≤ 131072
  base : readLE m 8 (w 13) = dst
  pos : readLE m 4 (w 13+8) = 0
  tape : readLE m 8 (w 13+16) = 0
  mode : kind (byte w m) = tag
  limit : literalCount w m ≤ w 14
  positive : 0 < literalCount w m
  exactSize : w 12 = used w m+1
  last : sequenceByte w m = 0

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM} {fuel dst pc : Nat}

theorem LiteralInput.call {tag : Nat} (h : LiteralInput domain w m dst tag) (plain : tag ≤ 1)
    (call : EmitCall w m t ZstdPC.block) (hit : Link.AtPC text domain s fuel ZstdPC.emit t (prepared w m)) :
    Emit.Resident domain t (prepared w m) dst (w 11+width w m) tag := by
  have := h.above
  have := h.data
  have := h.range
  have := h.top
  have exactSize := h.exactSize
  unfold used at exactSize
  have := h.small
  have := h.limit
  have keep (i : Nat) (lo : w 13 ≤ i) : prepared w m i = m i :=
    (prepared.scratch w m).outside h.space i (.inr (by omega))
  obtain ⟨ptr, mode, length⟩ := prepared.fields (m := m) h.toInput (by omega)
  have fits : ∀ i, t i < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := hit
    intro i
    by_cases physical : 0 < i ∧ i < 32
    · obtain ⟨word, val, _⟩ := ready.gprs ⟨i-1, by omega⟩
      change word.toNat = t (i-1+1) at val
      rw [Nat.sub_add_cancel physical.1] at val
      rw [← val]; exact word.isLt
    rw [call.kept i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)]
    exact h.fits i
  refine ⟨fits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, plain, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Emit.sp, call.stack, call.output, call.literals, call.count]
  · exact h.room
  · exact h.emitStack
  · exact h.output
  · exact fun i lo hi => h.mapped i (by omega) (by omega)
  · omega
  · omega
  · exact h.positive
  · omega
  · exact (read_same _ _ (fun i lo hi => keep i (by omega))).trans h.tape
  · exact (read_same _ _ (fun i lo hi => keep i lo)).trans h.base
  · exact (read_same _ _ (fun i lo hi => keep i (by omega))).trans h.pos
  · exact mode.trans h.mode
  · exact ptr
  exact length

theorem LiteralInput.invoke {tag : Nat} (h : LiteralInput domain w m dst tag)
    (plain : tag ≤ 1) (hit : Link.AtPC text domain s fuel ZstdPC.block w m) (link : w 1 = address pc) :
    ∃ t, EmitCall w m t ZstdPC.block ∧ Emit.Resident domain t (prepared w m) dst (w 11+width w m) tag ∧
      Emit.Destination domain t dst ∧ Link.AtPC text domain s (fuel+65) ZstdPC.emit t (prepared w m) := by
  have := h.exactSize
  have := h.positive
  have := h.top
  have := h.above
  have := h.data
  have := h.target
  have := h.limit
  have invoke := zstdBlockNoSequences hit h.toInput link (by rw [h.mode]; exact plain)
    h.limit (by omega) h.last
  rw [if_neg (by omega)] at invoke
  obtain ⟨t, call, entry⟩ := invoke
  have emitter := h.call plain call entry
  have target : Emit.Destination domain t dst := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [call.count]; have := h.bound; omega
    · rw [call.count]; exact fun i lo hi => h.buffer i lo (by omega)
    · rw [call.stack]; omega
    rw [call.literals]; omega
  exact ⟨t, call, emitter, target, entry⟩

def repeated (w t : Registers) (m : RAM) (dst : Nat) :=
  Emit.drained t (Link.fillBytes (Emit.advanced t (prepared w m)) dst
    (prepared w m (w 11+width w m)).toNat (t 13))

structure Written (w : Registers) (m a : RAM) (dst tag : Nat) : Prop where
  bytes : ∀ i, i < literalCount w m →
    a (dst + i) = m (w 11+width w m + if tag = 0 then i else 0)
  pos : readLE a 4 (w 13+8) = literalCount w m
  keep : ∀ i, w 2 ≤ i → i < dst → (i < w 13+8 ∨ w 13+12 ≤ i) → a i = m i

theorem LiteralInput.written {tag : Nat} {a : RAM} (h : LiteralInput domain w m dst tag)
    (call : EmitCall w m t ZstdPC.block)
    (emitter : Emit.Resident domain t (prepared w m) dst (w 11+width w m) tag)
    (before : ∀ i, sp w+744 ≤ i → i < dst → a i = Emit.advanced t (prepared w m) i)
    (output : ∀ i, i < literalCount w m →
      a (dst + i) = m (w 11+width w m + if tag = 0 then i else 0)) :
    (∀ i, sp w+744 ≤ i → i < w 2 → a i = prepared w m i) ∧ Written w m a dst tag := by
  have := h.above
  have := h.target
  have := h.top
  have := h.small
  have := h.limit
  have outer (i : Nat) (lo : sp w+744 ≤ i) (hi : i < dst)
      (away : i < w 13+8 ∨ w 13+12 ≤ i) : a i = prepared w m i := by
    rw [before i lo hi, Emit.advanced, call.output, store_outside _ _ _ _ _ away,
      emitter.keep i (by rw [call.stack]; omega)]
  refine ⟨fun i lo hi => outer i lo (by omega) (by omega), ⟨output, ?_, ?_⟩⟩
  · refine Eq.trans (read_same (other := Emit.advanced t (prepared w m)) _ _
      (fun i lo hi => before i (by omega) (by omega))) ?_
    rw [Emit.advanced, call.output, call.count]
    exact read_store _ _ _ _ (by omega)
  intro i lo hi away
  exact (outer i (by omega) hi away).trans ((prepared.scratch w m).outside h.space i (.inr lo))

theorem LiteralInput.result (h : LiteralInput domain w m dst 1)
    (call : EmitCall w m t ZstdPC.block)
    (emitter : Emit.Resident domain t (prepared w m) dst (w 11+width w m) 1) :
    (∀ i, sp w+744 ≤ i → i < w 2 → repeated w t m dst i = prepared w m i) ∧
      Written w m (repeated w t m dst) dst 1 := by
  have := h.above
  have := h.target
  have := h.top
  have := h.data
  apply h.written call emitter
  · intro i lo hi
    rw [repeated, Emit.drained, call.literals, store_outside _ _ _ _ _ (by omega),
      Link.fillBytes, if_neg (by omega)]
  intro i inside
  rw [repeated, Emit.drained, call.literals, store_outside _ _ _ _ _ (by omega),
    Link.fillBytes, call.count, if_pos (by omega),
    (prepared.scratch w m).outside h.space _ (.inr (by omega))]
  simp

theorem zstdRepeatBlock (hit : Link.AtPC text domain s fuel ZstdPC.block w m)
    (h : LiteralInput domain w m dst 1) (link : w 1 = address pc) :
    Link.ThroughFills text domain (fun back => ∃ r a, Preserved w r ∧ r 10 = 1 ∧
      Written w m a dst 1 ∧ Link.AtPC text domain back 38 pc r a) s := by
  obtain ⟨t, call, emitter, target, entry⟩ := h.invoke (by decide) hit link
  have := h.above
  have := h.data
  have := h.top
  have := h.exactSize
  have usedEq : used w m = width w m+1 := by rw [used, cost, h.mode, if_neg (by decide)]
  have run := Emit.zstdEmitRle entry emitter call.link
    (fun i lo hi => h.source i (by omega) (by omega)) (by rw [call.stack]; omega)
    (by rw [call.output]; omega) target
  obtain ⟨keep, result⟩ := h.result call emitter
  apply run.map
  rintro back ⟨u, same, ok, returned⟩
  obtain ⟨r, intact, value, exit⟩ := zstdBlockAfterEmit h.toInput link call same keep returned
  exact ⟨r, _, intact, value.trans ok, result, exit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
