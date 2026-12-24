import WalkHelper

/-! A helper may borrow a positive span into its locals. The RV64
  code masks null data pointers, so re-reading the span needs non-null input. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Borrowed (domain : Nat → Prop) (dst ptr k : Nat) (a : RAM) (bs : List UInt8) : Prop where
  slot : Mapped domain 8 dst
  pointer : readLE a 8 dst = ptr
  fits : ptr+k ≤ 2^64
  mapped : Mapped domain k ptr
  bytes : ∀ i, i < k → ∀ b, bs[i]? = some b → readLE a 1 (ptr + i) = b.toNat

variable {l : Helper} {domain : Nat → Prop} {v u w : Registers} {pc p len dst k fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8}

def spanRAM (v : Registers) (dst p len k : Nat) (bs : List UInt8) (a : RAM) :=
  OperandReader.advance (v 12) len bs k
    (storeLE (storeLE a 8 (dst+8) k) 8 dst (p+(len-bs.length)))

theorem Nested.span (n : Nested l domain v pc u m w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (area : l.local v dst 16) (positive : 0 < k) (ok : k ≤ bs.length) :
    let after := spanRAM v dst p len k bs a
    Nested l domain v pc u m w after ∧ OperandReader (v 12) p len after (bs.drop k) ∧
      Borrowed domain dst (p+(len-bs.length)) k after bs := by
  have := h.reader
  have := h.bytes
  have := h.top
  have := h.room
  have := l.below h
  have := input.remaining
  have := input.separate
  have := input.range
  unfold Helper.local at area
  let z := storeLE (storeLE a 8 (dst+8) k) 8 dst (p+(len-bs.length))
  have live : Nested l domain v pc u m w z :=
    (n.store h (dst := dst+8) (k := 8) (by unfold Helper.local; omega) k).store h
      (by unfold Helper.local; omega) _
  have r : OperandReader (v 12) p len z bs := by
    refine input.keep ?_
    intro i region
    unfold z
    rw [store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega)]
  refine ⟨live.advance h, r.skip ok, fun i lo hi => h.stack i (by omega) (by omega),
    ?_, by omega, fun i lo hi => h.program i (by omega) (by omega), ?_⟩
  · rw [spanRAM, OperandReader.advance, read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  intro i bound b eq
  rw [spanRAM, OperandReader.advance, read_disjoint _ _ _ _ _ _ (by omega)]
  exact r.bytes i b eq

theorem Nested.borrow {take next : Nat} (n : Nested l domain v pc u m w a)
    (leaf : Link.Leaf text take rsTakeBytes)
    (call : Link.AtPC text domain s fuel take w a) (link : w 1 = address next)
    (rd : w 10 = v 12) (count : w 11 = k) (out : w 12 = dst) (area : l.local v dst 16)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (nonnull : p ≠ 0) (positive : 0 < k) (slot : dst ≠ 0) :
    ∃ t, Preserved w t ∧
      if k ≤ bs.length then
        let z := spanRAM v dst p len k bs a
        t 10 = 1 ∧ Nested l domain v pc u m t z ∧
          Link.AtPC text domain s (fuel+18) next t z ∧
          OperandReader (v 12) p len z (bs.drop k) ∧
          Borrowed domain dst (p+(len-bs.length)) k z bs
      else t 10 = 0 ∧ Link.AtPC text domain s (fuel+18) next t a := by
  obtain ⟨cpu, steps, entry, mapped⟩ := call
  have := h.top
  have := h.reader
  have := h.fits 2
  have := l.below h
  have := area.1
  have := area.2.1
  have total := Nat.sub_add_cancel input.remaining
  have run := verifier_take leaf entry mapped link (by rw [rd]; exact input.room) (by omega)
    (show len-bs.length+bs.length < 2^64 by rw [total]; exact input.fits)
    (by omega) (by rw [rd]; exact h.header) (data := p) (by rw [rd]; exact input.data)
    (by rw [rd, total]; exact input.size) (by rw [rd]; exact input.pos)
  rw [rd, count, out] at run
  obtain ⟨t, abi, status, done, more, ready⟩ := run
  refine ⟨t, abi, ?_⟩
  by_cases ok : k ≤ bs.length
  · have := input.range
    have := input.remaining
    rw [if_pos ok] at status ⊢
    rw [Take.after, if_pos ok, Take.output, if_neg slot, RVReader.borrowed, if_neg nonnull,
      Nat.mod_eq_of_lt (by omega)] at ready
    have span := (n.resume abi).span h input area positive ok
    exact ⟨status, span.1, ⟨done, steps.append more, ready⟩, span.2⟩
  rw [if_neg ok] at status ⊢
  rw [Take.after, if_neg ok] at ready
  exact ⟨status, done, steps.append more, ready⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
