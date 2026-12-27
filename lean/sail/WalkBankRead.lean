import WalkBankModel

/-! The bank scanner uses the same call sequence for byte and word
  reads. On failure the word reader may already have advanced the cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Bank

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start site byte take word cursor fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs banks wire : List UInt8} {b k age : UInt8}
  {d id dst selector arg : Nat}
  {slot offset next resultPC : Nat} {tail : Option Bytes}

abbrev Step (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc p len : Nat) (m : RAM) (wire : Bytes) (tail : Option Bytes) :=
  OperandStep text domain s v pc p len m (frame wire tail)

theorem Reader.finish (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+73) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+423))
    (out : ScanResult v p len a (w 10) (frame wire tail)) :
    Step text domain s v pc p len m wire tail := by
  obtain ⟨_, t, _, fixed, eq, back⟩ := n.finish h r.exit_.image r.code.pop hit link
  have ret := r.exit_.packed (back.then_tail r.exit_.image (by decide) (r.entry.back t)) fixed
  rw [eq] at ret
  exact out.step n.same (fun _ => ret)

theorem Reader.ok (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+67) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+423))
    (input : OperandReader (v 12) p len a bs) :
    Step text domain s v pc p len m wire (some bs) := by
  have last := hit.then_tail r.exit_.image (by decide) (r.code.ok rv w)
  exact r.finish h last (n.write 10 _ (by decide)) link ⟨rfl, input⟩

theorem scratch (h : Caller domain v pc p len) :
    v 2-288 ≤ layout.bottom v ∧ layout.bottom v+160 = v 2 ∧ layout.bottom v+160 < 2^64 := by
  have := layout.top h
  have := h.top
  have := h.fits 2
  have : layout.size = 48 := rfl
  exact ⟨layout.below h, by omega, by omega⟩

def keep (v : Registers) (a z : RAM) (slot size : Nat) :=
  ∀ i, layout.bottom v ≤ i → i < layout.bottom v+16 →
    (i < layout.bottom v+slot ∨ layout.bottom v+slot+size ≤ i) → z i = a i

def Read (domain : Nat → Prop) (v : Registers) (pc : Nat) (u : Registers) (m : RAM)
    (w : Registers) (a : RAM) (text : List Nat) (s : Cpu) (p len slot size next : Nat)
    (parsed : Option (Nat × Bytes)) :=
  ∃ t z cost, Restores w t ∧ Nested layout domain v pc u m t z ∧ keep v a z slot size ∧
    t 10 = (if parsed.isSome then 1 else 0) ∧ Link.AtPC text domain s cost next t z ∧
    ∀ x rest, parsed = some (x,rest) →
      OperandReader (v 12) p len z rest ∧ readLE z size (layout.bottom v+slot) = x

private theorem args (n : Nested layout domain v pc u m w a) (h : Caller domain v pc p len)
    (rd : w 8 = v 12) (small : slot ≤ 15) :
    let t := put (Batch.wordArgs rv w slot) 1 (address next)
    Restores w t ∧ Nested layout domain v pc u m t a ∧
      t 10 = v 12 ∧ t 11 = layout.bottom v+slot := by
  have := (scratch h).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i ra quiet
    have ne : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
    simp only [Batch.wordArgs, put, ra, ne, ↓reduceIte]
  · unfold Batch.wordArgs
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  · change rv.plus (w 8) 0 = v 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  change rv.plus (w 2) slot = layout.bottom v+slot
  rw [n.sp]; exact Nat.mod_eq_of_lt (by omega)

theorem Reader.wordRead (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel offset w a)
    (n : Nested layout domain v pc u m w a) (input : OperandReader (v 12) p len a bs)
    (rd : w 8 = v 12) (small : slot+4 ≤ 16)
    (call : ∀ op t, runSegment (loadLinked text 0) op 4 offset t =
      runSegment (loadLinked text 0) op 2 (offset+2) (Batch.wordArgs op t slot))
    (target : Replay.callTarget (loadLinked text 0) (offset+2) = some (address word)) :
    Read domain v pc u m w a text s p len slot 4 (offset+4) (ReleaseBatch.u32 bs) := by
  have ready := call rv w
  rw [Replay.direct_call target] at ready
  have first := hit.then_tail r.exit_.image (by decide) ready
  obtain ⟨pre, live, reader, dst⟩ := args (next := offset+4) (slot := slot) n h rd (by omega)
  obtain ⟨_, _, _⟩ := scratch h
  have := h.reader
  have := h.bytes
  have := h.top
  obtain ⟨t, z, abi, status, back, _, same, parsed⟩ := operand_word r.word first
    (pc := offset+4) rfl reader dst h.header h.program input (by omega) (by omega) (by omega)
  rw [← Batch.word_source]
  have now := live.resume abi
  have localSlot : layout.local v (layout.bottom v+slot) 4 :=
    layout.inner h small (by decide)
  have inner := localSlot.2.1
  have := n.outer.sp
  refine ⟨t, z, _, fun i ra quiet => (abi i quiet).trans (pre i ra quiet),
    ⟨now.outer.keep (Restores.refl _) ?_, ?_, now.sp, now.fixed, ?_⟩, ?_, status, back, parsed⟩
  · intro i lo hi
    exact same i (by omega) (.inr (by omega))
  · intro i stack cur
    exact (same i cur (.inr (by omega))).trans (now.same i stack cur)
  · intro x mem
    have := layout.bounds x mem
    have : layout.low = 16 := rfl
    have : layout.size = 48 := rfl
    exact (read_same _ _ fun i lo hi => same i (by omega) (.inr (by omega))).trans
      (now.saved x mem)
  intro i lo hi other
  exact same i (by omega) (.inr other)

def byteValue : Bytes → Option (Nat × Bytes)
  | [] => none
  | x::xs => some (x.toNat,xs)

theorem Reader.byteRead (r : Reader text start site byte take word cursor)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel offset w a)
    (n : Nested layout domain v pc u m w a) (input : OperandReader (v 12) p len a bs)
    (rd : w 8 = v 12) (small : slot+1 ≤ 16)
    (siteCode : Batch.WordSite (loadLinked text 0) offset (site+73) byte slot) :
    Read domain v pc u m w a text s p len slot 1 (offset+4) (byteValue bs) := by
  have first := hit.then_tail r.exit_.image (by decide) (siteCode.invoke w)
  obtain ⟨pre, live, reader, dst⟩ := args (next := offset+4) (slot := slot) n h rd (by omega)
  obtain ⟨t, abi, now, status, back, more⟩ := live.byte r.byte first (next := offset+4) rfl
    reader dst (layout.inner h small (by decide)) h input
  have := h.reader
  obtain ⟨_, _, _⟩ := scratch h
  refine ⟨t, _, _, fun i ra q => (abi i q).trans (pre i ra q), now, ?_, ?_, back, ?_⟩
  · intro i lo hi sep
    cases bs with
    | nil => rfl
    | cons x xs =>
      simp only [operandByteRAM, OperandReader.advance]
      rw [store_outside _ _ _ _ _ sep, store_outside _ _ _ _ _ (by omega)]
  · cases bs <;> exact status
  intro x rest good
  cases bs with
  | nil => contradiction
  | cons y ys =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj good)
    exact ⟨more, read_store _ _ _ _ y.toNat_lt⟩

def Next (domain : Nat → Prop) (v : Registers) (pc : Nat) (u : Registers) (m : RAM)
    (w : Registers) (a : RAM) (text : List Nat) (s : Cpu) (p len slot size next : Nat)
    (value : Nat) (rest : Bytes) :=
  ∃ t z cost, Restores w t ∧ Nested layout domain v pc u m t z ∧ keep v a z slot size ∧
    Link.AtPC text domain s cost next t z ∧ OperandReader (v 12) p len z rest ∧
    readLE z size (layout.bottom v+slot) = value

theorem Reader.test {reader size : Nat} {parsed : Option (Nat × Bytes)}
    (r : Reader text start site byte take word cursor) (h : Caller domain v pc p len) (link : u 1 = address (start+423))
    (siteCode : Batch.WordSite (loadLinked text 0) offset (site+73) reader slot)
    (read : Read domain v pc u m w a text s p len slot size (offset+4) parsed) :
    match (generalizing := false) parsed with
    | none => Step text domain s v pc p len m wire none
    | some (value, rest) => Next domain v pc u m w a text s p len slot size (offset+5) value rest := by
  obtain ⟨t, z, _, abi, live, same, status, back, more⟩ := read
  have branch := siteCode.status t
  cases parsed with
  | none =>
    change t 10 = 0 at status
    rw [if_pos status] at branch
    exact r.finish h (back.then_tail r.exit_.image (by decide) branch) live link status
  | some x =>
    obtain ⟨value, rest⟩ := x
    change t 10 = 1 at status
    rw [if_neg (by omega)] at branch
    exact ⟨t, z, _, abi, live, same, back.then_tail r.exit_.image (by decide) branch, more _ _ rfl⟩

end Bank

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
