import BatchScan

/-! Each packed argument starts with two canonical ULEB32 words.
The call sites differ in the scratch slot and the return PC. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def wordArgs (op : Alu) (w : Registers) (slot : Nat) :=
  put (put w 11 (op.plus (w 2) slot)) 10 (op.plus (w 8) 0)

structure WordSite (code : List Insn) (start reject reader slot : Nat) : Prop where
  setup : ∀ op w, runSegment code op 4 start w =
    runSegment code op 2 (start+2) (wordArgs op w slot)
  target : Replay.callTarget code (start+2) = some (address reader)
  status : ∀ w, runSegment code rv 1 (start+4) w =
    if w 10 = 0 then .tail (address reject) w else .tail (address (start+5)) w

structure Words (code : List Insn) (l : Site) (reader : Nat) : Prop where
  selector : WordSite code (l.start+42) l.reject reader 68
  argument : WordSite code (l.start+47) l.reject reader 64

structure Operands (domain : Nat → Prop) (v : Registers) (d p len : Nat)
    (m : RAM) (bs : List UInt8) : Prop where
  sep : Separate v d p len
  header : Mapped domain 24 (v 11)
  program : Mapped domain len p
  reader : OperandReader (v 11) p len m bs

variable {domain : Nat → Prop} {v w : Registers} {d p len pc count : Nat} {m a : RAM}
  {bs memory : List UInt8} {r : CSource.Reader} {id : UInt8} {more : Bool}

theorem Input.operands (arg : Input domain (fromCaller v d) m memory r p count more)
    (sep : Separate v d p r.len) (wire : r.unread memory = id :: bs)
    (pos : readLE a 8 (v 11+16) = r.pos+1)
    (same : ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) :
    Operands domain v d p r.len a bs := by
  have initial : OperandReader (v 11) p r.len m (r.unread memory) := arg.reader
  rw [wire] at initial
  have size := CSource.Reader.unread_length arg.live
  rw [wire] at size
  have := arg.live.cursor
  have cursor : readLE a 8 (v 11+16) = r.len-(id :: bs).length+1 := by omega
  exact ⟨sep, arg.header, arg.program (by rw [wire]; simp),
    initial.after_read (by simp) sep.reader.symm sep.program.symm cursor (fun i rd sp => same i sp rd)⟩

theorem Operands.keep (h : Operands domain v d p len m bs)
    (same : ∀ i, (v 11 ≤ i ∧ i < v 11+24) ∨ (p ≤ i ∧ i < p+len) → a i = m i) :
    Operands domain v d p len a bs :=
  { h with reader := h.reader.keep same }

theorem word_source (bs : List UInt8) : OperandReader.word32 bs = ReleaseBatch.u32 bs := by
  have eq := ReleaseBatch.u32_native bs
  rw [Header.read_u32_eq] at eq
  rw [OperandReader.word32, ← eq]
  cases ReleaseBatch.u32 bs with
  | none => rfl
  | some pair =>
    obtain ⟨x, rest⟩ := pair
    change some (x, (rest.map UInt8.toFin).map UInt8.ofFin) = some (x, rest)
    rw [List.map_map, show UInt8.ofFin ∘ UInt8.toFin = _root_.id from rfl, List.map_id]

variable {text : List Nat} {start reject reader slot fuel : Nat} {s : Cpu}

theorem WordSite.invoke (layout : WordSite (loadLinked text 0) start reject reader slot)
    (w : Registers) :
    runSegment (loadLinked text 0) rv 4 start w =
      .tail (address reader) (put (wordArgs rv w slot) 1 (address (start+4))) := by
  rw [layout.setup, Replay.direct_call layout.target]

/-- Either status preserves the iteration index and descriptor.
Failure advances the cursor but cannot change the destination slot. -/
theorem WordSite.read (layout : WordSite (loadLinked text 0) start reject reader slot)
    (leaf : Link.Leaf text reader ulebBytes)
    (hit : Link.AtPC text domain s fuel start w m)
    (state : Active domain v pc d w m) (input : Operands domain v d p len m bs)
    (scratch : 24 ≤ slot ∧ slot+4 ≤ 72) :
    let parsed := ReleaseBatch.u32 bs
    let dst := base v+slot
    ∃ u a, Active domain v pc d u a ∧ u 22 = w 22 ∧ u 26 = w 26 ∧
      Link.AtPC text domain s (fuel+59) (if parsed.isSome then start+5 else reject) u a ∧
      readLE a 8 (v 11+16) = len-bs.length + consumedDigits (bs.map UInt8.toFin) ∧
      (∀ i, (i < v 11+16 ∨ v 11+24 ≤ i) → (parsed = none ∨ i < dst ∨ dst+4 ≤ i) → a i = m i) ∧
      ∀ x rest, parsed = some (x,rest) → Operands domain v d p len a rest ∧ readLE a 4 dst = x := by
  let t := put (wordArgs rv w slot) 1 (address (start+4))
  have top := state.frame.top
  rw [state.sp] at top
  have := state.frame.room
  have := input.sep.reader
  have := input.sep.program
  have rd : t 10 = v 11 := by
    change rv.plus (w 8) 0 = _
    rw [state.reader]
    exact Nat.mod_eq_of_lt (by have := input.reader.room; omega)
  have dst : t 11 = base v+slot := by
    change rv.plus (w 2) slot = _
    rw [state.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have call := hit.then_tail leaf.toImage (by decide) (layout.invoke w)
  have word := operand_word leaf call (pc := start+4) rfl rd dst input.header
    input.program input.reader (by omega) (by omega) (by omega)
  rw [word_source] at word
  obtain ⟨u, a, abi, status, back, pos, same, value⟩ := word
  have fixed : Fixed w t :=
    (((Fixed.refl w).put 11 _ (by decide)).put 10 _ (by decide)).put 1 _ (by decide)
  have kept : Fixed t u := fun i quiet _ => abi i quiet
  refine ⟨u, a, (state.move (fixed.trans kept)).store ?_, abi 22 rfl, abi 26 rfl, ?_,
    pos, same, ?_⟩
  · intro i inside
    exact same i (by omega) (.inr (by omega))
  · apply back.then_segment leaf.toImage (k := 1) (by decide)
    rw [layout.status, status]
    cases (ReleaseBatch.u32 bs).isSome <;> exact ⟨trivial, rfl⟩
  · intro x rest valid
    obtain ⟨live, stored⟩ := value x rest valid
    exact ⟨{ input with reader := live }, stored⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
