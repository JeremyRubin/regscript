import ZstdLiteralBlock

/-! A single raw literal is copied inline. Longer raw sections issue
  one memcpy with disjoint spans. The proof constructs a possible return
  and continues from every return satisfying the copy and ABI contract. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

inductive WithCopy (domain : Nat → Prop) (dst src n : Nat) (post : Cpu → Prop) : Cpu → Prop where
  | done {s} : n ≤ 1 → post s → WithCopy domain dst src n post s
  | call {s fuel w m} : 1 < n → Link.AtPC text domain s fuel 49152 w m →
      Link.MoveCall domain w (ZstdPC.emit+354) → w 10 = dst → w 11 = src → w 12 = n →
      (src+n ≤ dst ∨ dst+n ≤ src) →
      (∃ back t, Ready back t (ptr (ZstdPC.emit+354)) ∧ Covers back (Link.moveBytes m dst src n) domain ∧
        Restores w t ∧ t 10 = dst) →
      (∀ back t, Ready back t (ptr (ZstdPC.emit+354)) → Covers back (Link.moveBytes m dst src n) domain →
        Restores w t → post back) → WithCopy domain dst src n post s

variable {domain : Nat → Prop} {s : Cpu} {dst src n fuel pc : Nat} {post other : Cpu → Prop}

theorem WithCopy.map (run : WithCopy domain dst src n post s)
    (f : ∀ t, post t → other t) : WithCopy domain dst src n other s := by
  cases run with
  | done small h => exact .done small (f _ h)
  | call many hit abi dest data len apart witness resume =>
    exact .call many hit abi dest data len apart witness
      (fun back t ready ram same => f back (resume back t ready ram same))

theorem WithCopy.nonempty (run : WithCopy domain dst src n post s) : ∃ t, post t := by
  cases run with
  | done _ h => exact ⟨_, h⟩
  | call _ _ _ _ _ _ _ witness resume =>
    obtain ⟨back, t, ready, ram, same, _⟩ := witness
    exact ⟨back, resume back t ready ram same⟩

namespace Block

variable {w t : Registers} {m : RAM}

def copied (w t : Registers) (m : RAM) (dst : Nat) :=
  let ptr := w 11+width w m
  Emit.drained t (Emit.shifted t ptr
    (Link.moveBytes (Emit.advanced t (prepared w m)) dst ptr (t 13)))

theorem LiteralInput.rawResult (h : LiteralInput domain w m dst 0)
    (call : EmitCall w m t ZstdPC.block)
    (emitter : Emit.Resident domain t (prepared w m) dst (w 11+width w m) 0) :
    (∀ i, sp w+744 ≤ i → i < w 2 → copied w t m dst i = prepared w m i) ∧
      Written w m (copied w t m dst) dst 0 := by
  have := h.above
  have := h.target
  have := h.top
  have := h.data
  apply h.written call emitter
  · intro i lo hi
    simp only [copied, Emit.drained, Emit.shifted, call.literals]
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      Link.moveBytes, if_neg (by omega)]
  intro i inside
  simp only [copied, Emit.drained, Emit.shifted, call.literals]
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    Link.moveBytes.read i (by rw [call.count]; exact inside), Emit.advanced, call.output,
    store_outside _ _ _ _ _ (by omega), emitter.keep _ (by rw [call.stack]; omega),
    (prepared.scratch w m).outside h.space _ (.inr (by omega)), if_pos trivial]

private theorem inlineMove (h : LiteralInput domain w m dst 0)
    (call : EmitCall w m t ZstdPC.block) (one : t 13 = 1)
    (emitter : Emit.Resident domain t (prepared w m) dst (w 11+width w m) 0) :
    let src := w 11+width w m
    let after := Emit.advanced t (prepared w m)
    storeLE after 1 dst (prepared w m src).toNat = Link.moveBytes after dst src (t 13) := by
  have := h.above
  have := h.top
  have := h.data
  dsimp only
  funext i
  by_cases eq : i = dst
  · subst i
    simp only [storeLE, ↓reduceIte]
    rw [one, Link.moveBytes, if_pos (by omega), Nat.sub_self, Nat.add_zero,
      Emit.advanced, call.output, store_outside _ _ _ _ _ (by omega),
      emitter.keep _ (by rw [call.stack]; omega)]
    simp
  rw [store_outside _ _ _ _ _ (by omega), Link.moveBytes, if_neg (by omega)]

theorem zstdRawBlock (hit : Link.AtPC text domain s fuel ZstdPC.block w m)
    (h : LiteralInput domain w m dst 0) (link : w 1 = address pc)
    (apart : 1 < literalCount w m →
      w 11+width w m+literalCount w m ≤ dst ∨ dst+literalCount w m ≤ w 11+width w m) :
    WithCopy domain dst (w 11+width w m) (literalCount w m) (fun back =>
      ∃ r a, Preserved w r ∧ r 10 = 1 ∧ Written w m a dst 0 ∧
        Link.AtPC text domain back (fuel+140) pc r a) s := by
  obtain ⟨t, call, emitter, target, entry⟩ := h.invoke (by decide) hit link
  obtain ⟨keep, result⟩ := h.rawResult call emitter
  have := h.above
  have := h.data
  have := h.top
  have := h.range
  have := h.exactSize
  have := h.positive
  have := call.count
  have usedEq : used w m = width w m+literalCount w m := by rw [used, cost, h.mode, if_pos rfl]
  by_cases one : t 13 = 1
  · apply WithCopy.done (by omega)
    obtain ⟨u, same, ok, returned⟩ := Emit.zstdEmitInline entry emitter call.link one
      (fun i lo hi => h.source i (by omega) (by omega)) (by rw [call.stack]; omega)
      (by rw [call.output]; omega) (by omega) target
    rw [inlineMove h call one emitter] at returned
    obtain ⟨r, intact, value, exit⟩ := zstdBlockAfterEmit h.toInput link call same keep returned
    exact ⟨r, _, intact, value.trans ok, result, exit⟩
  have many : 1 < literalCount w m := by omega
  have sep := apart many
  obtain ⟨r, jump, abi, dest, data, len, _, witness, resume⟩ :=
    Emit.zstdEmitRaw entry emitter call.link one
      (fun i lo hi => h.source i (by omega) (by omega)) (by omega) target
      (by rw [call.count]; exact sep)
  rw [call.count] at witness
  apply WithCopy.call many jump abi dest data (len.trans call.count) sep witness
  intro back y ready ram restored
  rw [← call.count] at ram
  obtain ⟨u, same, ok, returned⟩ := resume back y ready ram restored
  obtain ⟨t', intact, value, exit⟩ := zstdBlockAfterEmit h.toInput link call same keep returned
  exact ⟨t', _, intact, value.trans ok, result, exit.weaken (fuel+100)⟩

end Block

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
