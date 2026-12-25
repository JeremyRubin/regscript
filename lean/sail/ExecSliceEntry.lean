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

private theorem modeTest (form : ReleaseSliceFields.Form) :
    rv.mask (formCode form) (2^64-2) ≠ rv.plus 0 22 ↔ afterTake form = 56 := by
  cases form with
  | program b => cases b <;> decide +kernel
  | _ => decide +kernel

private theorem countTest (form : ReleaseSliceFields.Form) (scalar : afterTake form = 56) :
    rv.plus (rv.ltU 0 (rv.plus (formCode form) (2^64-48))) 3 = ReleaseSliceFields.size form := by
  cases form with
  | short | scalar => decide +kernel
  | program b => exact absurd scalar (by change ¬ (23 = 56); decide)

private theorem scalarRegs (op : Alu) (live : Active domain v t pc m) (link : Nat) :
    let u := put (scalarArgs op t) 1 link
    Active domain v u pc m ∧ u 19 = t 19 ∧ u 1 = link ∧ u 10 = op.plus (t 13) 0 ∧
      u 11 = op.plus (op.ltU 0 (op.plus (t 19) (2^64-48))) 3 ∧ u 12 = op.plus (t 2) 0 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold scalarArgs
  iterate 6 refine Active.put ?_ _ _ (by decide)
  exact live

private theorem scalarCount (k : Nat) (formReg : k = formCode form)
    (scalar : afterTake form = 56) :
    rv.plus (rv.ltU 0 (rv.plus k (2^64-48))) 3 = ReleaseSliceFields.size form :=
  formReg.symm ▸ countTest form scalar

private theorem EntryCode.args
    (code : EntryCode (loadLinked text 0) slice take)
    (image : Link.Image text) (live : Active domain v t pc m)
    (formReg : t 19 = formCode form)
    (rd : rv.plus (t 13) 0 = v 11)
    (next : Link.AtPC text domain s fuel
      (if afterTake form = 56 then slice+49 else slice+18) t m) :
    ∃ n u, Active domain v u pc m ∧ u 19 = formCode form ∧
      u 1 = address (slice+afterTake form) ∧ u 10 = v 11 ∧
      u 11 = ReleaseSliceFields.size form ∧ u 12 = base v ∧
      Link.AtPC text domain s n take u m := by
  have stack := live.stack
  have sp : rv.plus (t 2) 0 = base v := by
    rw [live.sp]
    have := stack.fits 2
    have := stack.top
    exact Nat.mod_eq_of_lt (by omega)
  by_cases scalar : afterTake form = 56
  · rw [if_pos scalar] at next
    have step := code.scalar rv t
    rw [Replay.direct_call code.scalarCall] at step
    obtain ⟨active, mode, link, ptr, size, dest⟩ := scalarRegs rv live (address (slice+56))
    exact ⟨_, _, active, mode.trans formReg, link.trans (by rw [scalar]), ptr.trans rd,
      size.trans (scalarCount _ formReg scalar), dest.trans sp,
      next.then_tail image (by decide) step⟩
  rw [if_neg scalar] at next
  have step := code.program rv t
  rw [Replay.direct_call code.programCall] at step
  let u := put (progArgs rv t) 1 (address (slice+23))
  have ret : afterTake form = 23 := by cases form <;> first | rfl | exact (scalar rfl).elim
  have size : ReleaseSliceFields.size form = 4 := by cases form <;> first | rfl | exact (scalar rfl).elim
  refine ⟨_, u, ?_, formReg, by rw [ret]; rfl, rd, by rw [size]; rfl, sp,
    next.then_tail image (by decide) step⟩
  unfold u progArgs
  iterate 4 refine Active.put ?_ _ _ (by decide)
  exact live

private theorem EntryCode.call (code : EntryCode (loadLinked text 0) slice take)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel slice v m)
    (stack : Stack domain v pc) (tag : v 12 = formCode form) :
    ∃ n u, Active domain v u pc (saved v m) ∧ u 19 = formCode form ∧
      u 1 = address (slice+afterTake form) ∧ u 10 = v 11 ∧
      u 11 = ReleaseSliceFields.size form ∧ u 12 = base v ∧
      Link.AtPC text domain s n take u (saved v m) := by
  obtain ⟨first, frame⟩ := code.toLayout.enter image hit stack
  let r := put v 2 (base v)
  let t := select rv r
  have clean (i : Nat) : rv.plus (v i) 0 = v i := Nat.mod_eq_of_lt (stack.fits i)
  have live : Active domain v t pc (saved v m) := by
    refine ⟨?_, clean 10, clean 13⟩
    unfold t select
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have formReg : t 19 = formCode form := (clean 12).trans tag
  have rd : rv.plus (t 13) 0 = v 11 := by
    change rv.plus (rv.plus (v 11) 0) 0 = _
    rw [clean, clean]
  apply code.args image live formReg rd (fuel := fuel+11+7)
  apply first.then_segment image (by decide)
  rw [code.init]
  change Link.Reaches _ (if t 11 ≠ t 12 then _ else _) _ _
  have cond : t 11 ≠ t 12 ↔ afterTake form = 56 := by
    change rv.mask (v 12) (2^64-2) ≠ rv.plus 0 22 ↔ _
    rw [tag]
    exact modeTest form
  by_cases scalar : afterTake form = 56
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
    (width : raw.length = ReleaseSliceFields.size form) :
    ∃ a n t ptr, Scratch v a m ∧ OperandReader (v 11) p len a rest ∧
      Active domain v t pc a ∧ t 10 = 1 ∧ t 19 = formCode form ∧
      Borrowed domain (base v) ptr (ReleaseSliceFields.size form) a raw ∧
      Link.AtPC text domain s n (slice+afterTake form) t a := by
  obtain ⟨_, u, active, mode, link, rd, count, dst, cpu, steps, entry, covered⟩ :=
    code.call leaf.toImage hit stack tag
  have := stack.fits 2
  have := stack.top
  let bs := raw++rest
  let k := ReleaseSliceFields.size form
  have ok : k ≤ bs.length := by simp [k, bs, width]
  have left : bs.length ≤ len := input.remaining
  have positive : 0 < k := by unfold k; cases form <;> simp [ReleaseSliceFields.size]
  have := input.range
  have := input.separate
  have total := Nat.sub_add_cancel left
  have initial : OperandReader (v 11) p len (saved v m) bs :=
    input.keep (fun i _ => saved.keep stack.room (by omega))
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
  refine ⟨z, _, t, ptr, fun i away cursor =>
    (stores i (by omega) cursor).trans (saved.keep stack.room (by omega)), ?_,
    active.keep abi (fun i lo hi => stores i (by omega) (by omega)), status,
    (abi 19 rfl).trans mode, ⟨fun i lo hi => stack.mapped i lo (by omega), ?_, ?_, ?_, ?_⟩,
    done, steps.append more, result, covered⟩
  · simpa only [z, bs, k, ← width, List.drop_left] using before.skip ok
  · unfold z OperandReader.advance a
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by unfold ptr; change _ < 2^64; omega)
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
