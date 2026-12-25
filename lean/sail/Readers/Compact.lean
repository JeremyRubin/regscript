import VerifierCompact
import RegScript.CSourcePolicyRead

/-! A noncanonical CompactSize field can be completely read and stored
before the minimality test rejects it. Compare the raw C reply to Sail. -/
namespace RegScript.RV64.SailProof.Readers

open CSource Verifier RVReader
open RestrictedC (compactProgram)

attribute [local irreducible] Reader.load Reader.byte? Reader.take Reader.payload

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {base pc data : Nat} {memory : Bytes} {r : Reader}

def compactRAM (rd dst before : Nat) (m : RAM) (reply : CompactIR.Reply) :=
  let a := if reply.reader.pos = before then m else storeLE m 8 (rd+16) reply.reader.pos
  match reply.stored with
  | none => a
  | some value => storeLE a 8 dst value

private theorem overwrite (m : RAM) (a x y : Nat) :
    storeLE (storeLE m 8 a x) 8 a y = storeLE m 8 a y := by
  have inside (m t : RAM) (n a v i : Nat) (lo : a ≤ i) (hi : i < a+n) :
      storeLE m n a v i = storeLE t n a v i := by
    induction n generalizing a v with
    | zero => omega
    | succ n ih =>
      simp only [storeLE]
      split
      · rfl
      exact ih _ _ (by omega) (by omega)
  funext i
  by_cases out : i < a ∨ a+8 ≤ i
  · rw [store_outside _ _ _ _ _ out, store_outside _ _ _ _ _ out, store_outside _ _ _ _ _ out]
  exact inside _ _ _ _ _ _ (by omega) (by omega)

private theorem payload {tail : Bytes} (after : (r.skip 1).Live memory (2^64-1))
    (rest : (r.skip 1).unread memory = tail) (tag : UInt8) (bound : compactProgram.width tag ≤ 8) :
    let width := compactProgram.width tag
    let n := VM.littleEndian (tail.take width)
    CompactIR.expectedLong memory (r.skip 1) tag =
      if width ≤ tail.length then
        ⟨(r.skip 1).skip width, decide (compactProgram.minimum.eval width ≤ n), some n⟩
      else ⟨r.skip 1, false, none⟩ := by
  intro width n
  have digits := PolicyRead.accumulate_eq (tail.take width) 0 0
    (by rw [Nat.zero_add]; exact Nat.le_trans (List.length_take_le ..) bound) (by decide)
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at digits
  unfold CompactIR.expectedLong
  dsimp only
  rw [Reader.payload_step after, rest]
  by_cases enough : width ≤ tail.length
  · simp only [show compactProgram.width tag ≤ tail.length from enough, enough, ↓reduceIte]
    exact congrArg (fun value => CompactIR.Reply.mk ((r.skip 1).skip width)
      (decide (compactProgram.minimum.eval width ≤ value)) (some value)) digits
  simp only [show ¬ compactProgram.width tag ≤ tail.length from enough, enough, ↓reduceIte]

private theorem effects (live : r.Live memory (2^64-1)) (rd dst p : Nat) (m : RAM) :
    let reply := CompactIR.expected memory r
    Compact.after rd dst p r.len (r.unread memory) m = compactRAM rd dst r.pos m reply ∧
      (reply.ok = true → reply.stored.isSome = true) := by
  have len := Reader.unread_length live
  have := live.cursor
  have pos : r.len - (r.unread memory).length = r.pos := by omega
  dsimp only [CompactIR.expected, Compact.after]
  rw [PolicyRead.byte_step live, pos]
  cases xs : r.unread memory with
  | nil => simp [compactRAM, compactEvents, header, applyStores]
  | cons tag tail =>
    rw [xs, List.length_cons] at len
    have after := Reader.skip_live live (n := 1) (by omega)
    have rest : (r.skip 1).unread memory = tail := by rw [Reader.unread_skip, xs]; rfl
    simp only [List.head?_cons, Option.map_some, compactEvents, header, visit,
      List.cons_append, List.nil_append, applyStores, tailEvents]
    by_cases small : tag < 253
    · have tiny : tag.toNat < compactProgram.marker := UInt8.lt_iff_toNat_lt.mp small
      simp [tiny, small, compactRAM, Reader.skip, applyStores]
    have large : ¬ tag.toNat < compactProgram.marker := fun h => small (UInt8.lt_iff_toNat_lt.mpr h)
    let width := compactProgram.width tag
    have bound : width ≤ 8 := (PolicyRead.compact_shifts tag (Nat.le_of_not_gt large)).2.1
    simp only [small, large, ↓reduceIte]
    rw [payload after rest tag bound]
    by_cases enough : width ≤ tail.length
    · rw (config := { transparency := .default }) [if_pos enough, if_pos enough]
      simp only [applyStores, stores_append, Compact.payload_stores, compactRAM,
        Reader.skip, overwrite]
      simp [show r.pos + 1 + compactProgram.width tag ≠ r.pos by omega]
      rfl
    rw (config := { transparency := .default }) [if_neg enough, if_neg enough]
    simp [compactRAM, Reader.skip, applyStores]

theorem compact (leaf : Link.Leaf text base rsCompactBytes) (entry : Ready s v (ptr base))
    (ram : Covers s m domain) (link : v 1 = address pc) (live : r.Live memory (2^64-1))
    (h : OperandReader (v 10) data r.len m (r.unread memory))
    (mapped : Mapped domain 24 (v 10)) (program : Mapped domain r.len data)
    (fits : v 11+8 ≤ 2^64) :
    ∃ reply w, PolicyRead.executeCompact memory r = some reply ∧ Preserved v w ∧
      w 10 = (if reply.ok then 1 else 0) ∧
      Link.AtPC text domain s 80 pc w (compactRAM (v 10) (v 11) r.pos m reply) := by
  obtain ⟨w, keep, status, run⟩ := verifier_compact leaf entry ram link rfl rfl
    mapped program h fits
  obtain ⟨stores, written⟩ := effects live (v 10) (v 11) data m
  rw [stores] at run
  refine ⟨_, w, PolicyRead.compact_execute live, keep, ?_, run⟩
  have flag := congrArg Option.isSome (PolicyRead.compact_step live)
  rw [PolicyRead.compact?, PolicyRead.compact_execute live, Option.bind_some, Option.isSome_map] at flag
  rw [status, ← flag]
  generalize CompactIR.expected memory r = reply at written ⊢
  obtain ⟨next, ok, stored⟩ := reply
  cases ok <;> cases stored <;> first | rfl | contradiction | simp at written

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Readers
