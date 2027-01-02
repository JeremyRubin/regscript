import ExecSliceEntryCode

/-! Choose the reader call from the form, enter the linked leaf and
  advance the caller's reader over the exact bytes checked by the scan. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc slice take fuel p len ptr : Nat}
  {form : ReleaseSliceFields.Form} {raw rest : List UInt8}

def Scratch (v : Registers) (a m : RAM) :=
  ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

private structure Entered (domain : Nat → Prop) (v t : Registers) (pc : Nat) (m : RAM)
    (pos : Nat) : Prop extends Active domain v t pc m where
  reader : t 18 = v 11
  kind : t 19 = v 12
  cursor : t 21 = pos

private theorem Entered.put {pos : Nat} (h : Entered domain v t pc m pos) (i x : Nat)
    (ok : volatile i = true ∨ i = 1) : Entered domain v (RV64.put t i x) pc m pos := by
  refine ⟨h.toActive.put i x (ok.imp_right (by rintro rfl; decide)), ?_, ?_, ?_⟩
  · have ne : 18 ≠ i := by rintro rfl; revert ok; decide
    exact (if_neg ne).trans h.reader
  · have ne : 19 ≠ i := by rintro rfl; revert ok; decide
    exact (if_neg ne).trans h.kind
  have ne : 21 ≠ i := by rintro rfl; revert ok; decide
  exact (if_neg ne).trans h.cursor

private def Called (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) (take pos link count : Nat) :=
  ∃ n u, Entered domain v u pc m pos ∧ u 1 = address link ∧ u 10 = v 11 ∧
    u 11 = count ∧ u 12 = base v ∧ Link.AtPC text domain s n take u m

private theorem Entered.called {pos link count : Nat}
    (h : Entered domain v t pc m pos) (size : t 11 = count)
    (hit : Link.AtPC text domain s fuel take (RV64.put (callArgs rv t) 1 (address link)) m) :
    Called text domain s v pc m take pos link count := by
  have rd : rv.plus (t 18) 0 = v 11 := by
    rw [h.reader]; exact Nat.mod_eq_of_lt (h.stack.fits 11)
  refine ⟨_, RV64.put (callArgs rv t) 1 (address link), ?_, rfl, rd, size, h.buffer, hit⟩
  unfold callArgs
  iterate 3 refine Entered.put ?_ _ _ (by decide)
  exact h

private theorem EntryCode.normal {pos count : Nat}
    (code : EntryCode (loadLinked text 0) slice take)
    (image : Link.Image text) (h : Entered domain v t pc m pos) (size : t 11 = count)
    (hit : Link.AtPC text domain s fuel (slice+94) t m) :
    Called text domain s v pc m take pos (slice+98) count := by
  have step := code.span rv t
  rw [Replay.direct_call code.scalarCall] at step
  exact h.called size (hit.then_tail image (by decide) step)

private theorem EntryCode.peek {f : UInt8} {bs : List UInt8}
    (code : EntryCode (loadLinked text 0) slice take)
    (image : Link.Image text) (h : Entered domain v w pc m (len-(f::bs).length))
    (size : w 11 = 3) (header : Mapped domain 24 (v 11))
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (f::bs))
    (hit : Link.AtPC text domain s fuel (slice+56) w m) :
    Called text domain s v pc m take (len-(f::bs).length)
      (slice + if Extensions.Packing.sliceTag f then 70 else 98)
      (if Extensions.Packing.sliceTag f then 2 else 3) := by
  let t := inspect rv w p f.toNat
  have held : Entered domain v t pc m (len-(f::bs).length) := by
    unfold t inspect
    iterate 5 refine Entered.put ?_ _ _ (by decide)
    exact h
  have next : Link.AtPC text domain s (fuel+6)
      (if t 12 ≠ t 13 then slice+94 else slice+62) t m := by
    have := input.remaining
    have := input.range
    have := input.room
    have : 0 < (f::bs).length := by simp
    apply hit.then_segment image (by decide)
    rw [code.tag, h.reader, h.cursor, show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => header i (by omega) (by omega)) input.data ?_
    rw [show rv.plus p (len-(f::bs).length) = p+(len-(f::bs).length)
          from Nat.mod_eq_of_lt (by omega),
        show rv.plus (p+(len-(f::bs).length)) 0 = p+(len-(f::bs).length)
          from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => wire i (by omega) (by omega)) input.head ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  have select : Extensions.Packing.sliceTag f = true ↔
      t 12 = t 13 ∧ maskRegs rv t 10 ≠ maskRegs rv t 12 := Slice.tag_iff f
  split at next
  · rename_i long
    rw [if_neg (fun yes => long (select.mp yes).1), if_neg (fun yes => long (select.mp yes).1)]
    exact code.normal image held size next
  rename_i low
  have mask := code.mask rv t
  dsimp only at mask
  have last := (held.put 10 (rv.mask (t 10) 176) (by decide)).put 12 (rv.plus 0 128) (by decide)
  split at mask
  · rename_i special
    have full := fun yes => (select.mp yes).2 special
    rw [if_neg full, if_neg full]
    exact code.normal image last size (next.then_tail image (by decide) mask)
  rename_i small
  have tiny := select.mpr ⟨Decidable.byContradiction low, small⟩
  rw [if_pos tiny, if_pos tiny]
  have branch := next.then_tail image (by decide) mask
  have step := code.tiny rv (maskRegs rv t)
  rw [Replay.direct_call code.tinyCall] at step
  exact (last.put 11 (rv.plus 0 2) (by decide)).called rfl (branch.then_tail image (by decide) step)

private theorem EntryCode.args
    (code : EntryCode (loadLinked text 0) slice take)
    (image : Link.Image text) (live : Entered domain v t pc m (len-(raw++rest).length))
    (formReg : v 12 = formCode form)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (raw++rest)) (positive : 0 < raw.length)
    (next : Link.AtPC text domain s fuel
      (if afterTake form = 98 then slice+51 else slice+20) t m) :
    Called text domain s v pc m take (len-(raw++rest).length)
      (slice+resume form raw) (spanSize form raw) := by
  by_cases scalar : afterTake form = 98
  · rw [if_pos scalar] at next
    have step := code.mode rv t
    rw [live.kind, formReg] at step
    have held := live.put 10 (rv.plus 0 48) (by decide)
    cases form with
    | program b => simp [afterTake] at scalar
    | scalar =>
      rw [if_pos (by decide +kernel)] at step
      have call := next.then_tail image (by decide) step
      exact code.normal image (held.put 11 (rv.plus 0 4) (by decide)) rfl
        (call.then_tail image (by decide) (code.scalar rv _))
    | short =>
      rw [if_neg (by decide +kernel)] at step
      have call := next.then_tail image (by decide) step
      let z := put t 10 (rv.plus 0 48)
      have reached : Link.AtPC text domain s (fuel+2+3) (slice+56)
          (put (put z 10 len) 11 (rv.plus 0 3)) m := by
        have := input.room
        have := input.remaining
        have : 0 < (raw++rest).length := by simp; omega
        apply call.then_segment image (by decide)
        rw [code.remaining, held.reader, held.cursor,
          show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega)]
        refine Link.Reaches.load (fun i lo hi => header i (by omega) (by omega)) input.size ?_
        dsimp only
        rw [if_neg (by omega)]
        exact Link.Reaches.tail _ _ _ _
      cases raw with
      | nil => contradiction
      | cons f bs =>
        exact code.peek image ((held.put 10 len (by decide)).put 11 (rv.plus 0 3) (by decide))
          rfl header wire input reached
  rw [if_neg scalar] at next
  have step := code.program rv t
  rw [Replay.direct_call code.programCall] at step
  cases form with
  | program b =>
    exact (live.put 11 (rv.plus 0 4) (by decide)).called rfl (next.then_tail image (by decide) step)
  | _ => exact (scalar rfl).elim

private theorem EntryCode.call (code : EntryCode (loadLinked text 0) slice take)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel slice v m)
    (stack : Stack domain v pc) (tag : v 12 = formCode form)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len (saved v m) (raw++rest)) (positive : 0 < raw.length) :
    Called text domain s v pc (saved v m) take (len-(raw++rest).length)
      (slice+resume form raw) (spanSize form raw) := by
  obtain ⟨first, frame⟩ := code.toLayout.enter image hit stack
  let r := put v 2 (bottom v)
  let t := select rv r (len-(raw++rest).length)
  have clean (i : Nat) : rv.plus (v i) 0 = v i := Nat.mod_eq_of_lt (stack.fits i)
  have live : Entered domain v t pc (saved v m) (len-(raw++rest).length) := by
    refine ⟨⟨?_, clean 10, clean 13⟩, clean 11, clean 12, rfl⟩
    unfold t select
    iterate 7 refine Frame.put ?_ _ _ (by decide)
    exact frame
  apply code.args image live tag header wire input positive (fuel := fuel+12+8)
  apply first.then_segment image (by decide)
  have off : rv.plus (r 11) 16 = v 11+16 := Nat.mod_eq_of_lt (by
    change v 11+16 < 2^64; have := input.room; omega)
  rw [code.init, off]
  refine Link.Reaches.load (fun i lo hi => header i (by omega) (by omega)) input.pos ?_
  change Link.Reaches _ (if t 11 ≠ t 12 then _ else _) _ _
  have cond : t 11 ≠ t 12 ↔ afterTake form = 98 := by
    change rv.mask (v 12) (2^64-2) ≠ rv.plus 0 22 ↔ _
    rw [tag]
    cases form with
    | program b => cases b <;> decide +kernel
    | _ => decide +kernel
  by_cases scalar : afterTake form = 98
  · rw [if_pos (cond.mpr scalar), if_pos scalar]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg (mt cond.mp scalar), if_neg scalar]
  exact Link.Reaches.tail _ _ _ _

theorem EntryCode.run (code : EntryCode (loadLinked text 0) slice take)
    (leaf : Link.Leaf text take rsTakeBytes) (hit : Link.AtPC text domain s fuel slice v m)
    (stack : Stack domain v pc) (tag : v 12 = formCode form) (slot : base v ≠ 0)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11)
    (wire : Mapped domain len p) (nonnull : p ≠ 0)
    (input : OperandReader (v 11) p len m (raw++rest))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (width : raw.length = spanSize form raw) :
    ∃ a n t ptr, Scratch v a m ∧ OperandReader (v 11) p len a rest ∧
      Tracked domain v t pc a ∧ t 10 = 1 ∧ t 19 = formCode form ∧
      Borrowed domain (base v) ptr (spanSize form raw) a raw ∧
      Link.AtPC text domain s n (slice+resume form raw) t a := by
  have := stack.fits 2
  have := stack.top
  let bs := raw++rest
  let k := spanSize form raw
  have ok : k ≤ bs.length := by simp [k, bs, width]
  have left : bs.length ≤ len := input.remaining
  have positive : 0 < k := by
    unfold k spanSize
    split <;> cases form <;> simp [ReleaseSliceFields.size]
  have := input.range
  have := input.separate
  have total := Nat.sub_add_cancel left
  have initial : OperandReader (v 11) p len (saved v m) bs :=
    input.keep (fun i _ => saved.keep stack.room (by omega))
  obtain ⟨_, u, active, link, rd, count, dst, cpu, steps, entry, covered⟩ :=
    code.call leaf.toImage hit stack tag header wire initial (by omega)
  obtain ⟨t, abi, status, done, more, result, covered⟩ := verifier_take leaf entry covered link
    (by rw [rd]; exact initial.room) (by omega)
    (show len-bs.length+bs.length < 2^64 by rw [total]; exact initial.fits)
    (by omega) (by rw [rd]; exact header) (data := p) (by rw [rd]; exact initial.data)
    (by rw [rd,total]; exact initial.size) (by rw [rd]; exact initial.pos)
  rw [count, if_pos ok] at status
  rw [rd, count, dst, Take.after, if_pos ok, Take.output, if_neg slot,
    RVReader.borrowed, if_neg nonnull, Nat.mod_eq_of_lt (by omega)] at covered
  let ptr := p+(len-bs.length)
  let a := storeLE (storeLE (saved v m) 8 (base v+8) k) 8 (base v) ptr
  let z := OperandReader.advance (v 11) len bs k a
  have stores (i : Nat) (away : i < base v ∨ base v+16 ≤ i)
      (cursor : i < v 11+16 ∨ v 11+24 ≤ i) : z i = saved v m i := by
    unfold z OperandReader.advance a
    rw [store_outside _ _ _ _ _ cursor, store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega)]
  have before : OperandReader (v 11) p len a bs := by
    apply initial.keep
    intro i scope
    unfold a
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  have pointer : readLE z 8 (base v) = ptr := by
    unfold z OperandReader.advance a
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by unfold ptr; change _ < 2^64; omega)
  have resumed : OperandReader (v 11) p len z rest := by
    simpa only [z, bs, k, ← width, List.drop_left] using before.skip ok
  refine ⟨z, _, t, ptr, fun i away cursor =>
    (stores i (by omega) cursor).trans (saved.keep stack.room (by omega)), resumed,
    ⟨active.toActive.keep abi (fun i lo hi => stores i (by omega) (by omega)),
      (abi 18 rfl).trans active.reader, (abi 19 rfl).trans active.kind, ?_⟩, status,
    (abi 19 rfl).trans (active.kind.trans tag), ⟨fun i lo hi => stack.scratch i lo (by omega),
      pointer, ?_, ?_, ?_⟩, done, steps.append more, result, covered⟩
  · rw [pointer, resumed.data, abi 21 rfl, active.cursor]
  · unfold ptr; omega
  · unfold ptr; exact fun i lo hi => wire i (by omega) (by omega)
  intro i lt b val
  have found : bs[i]? = some b := by
    rw [show bs = raw++rest from rfl, List.getElem?_append_left (by omega)]
    exact val
  unfold z OperandReader.advance
  rw [read_disjoint _ _ _ _ _ _ (by unfold ptr; omega)]
  exact before.bytes i b found

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
