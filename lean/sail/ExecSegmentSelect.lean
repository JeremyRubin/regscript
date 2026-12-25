import ExecSegmentSelectCode
import RegScript.RV.Verifier.OperandReader

/-! Check the loop counter, advance the reader exactly once and
  distinguish an ordinary source from a bank suffix. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {text : List Nat} {pc start fuel p len i n : Nat} {sel : UInt8} {bs : Bytes}

theorem Live.keep (h : Live domain v w pc m i n)
    (regs : Preserved w u) (same : ∀ k, base v ≤ k → k < v 2 → a k = m k) :
    Live domain v u pc a i n := by
  have := h.stack.top
  exact ⟨h.toFrame.keep regs (fun k lo hi => same k (by omega) hi),
    (regs 8 rfl).trans h.machine, (regs 9 rfl).trans h.dest, (regs 18 rfl).trans h.count,
    (regs 19 rfl).trans h.parts, (regs 20 rfl).trans h.reader, (regs 21 rfl).trans h.first,
    (regs 22 rfl).trans h.next, (regs 23 rfl).trans h.index, (regs 25 rfl).trans h.total,
    (regs 26 rfl).trans h.cutoff, (regs 27 rfl).trans h.limit,
    (read_same _ _ (fun k lo hi => same k lo (by omega))).trans h.scratch⟩

theorem SelectCode.advance (code : SelectCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+60) w m)
    (live : Live domain v w pc m i n) (bound : i < 64) :
    ∃ u, Live domain v u pc m (i+1) n ∧ Link.AtPC text domain s (fuel+2)
      (if i+1 = v 14 then start+216 else start+62) u m := by
  have index : rv.addWord (w 23) 1 = i+1 := by
    rw [live.index]
    exact (show ∀ j : Fin 64, rv.addWord j.val 1 = j.val+1 by decide +kernel) ⟨i,bound⟩
  refine ⟨put w 23 (rv.addWord (w 23) 1), ⟨live.toFrame.put _ _ (by decide),
    live.machine, live.dest, live.count, live.parts, live.reader, live.first, live.next, index,
    live.total, live.cutoff, live.limit, live.scratch⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.step]
  dsimp only
  rw [show put w 23 (rv.addWord (w 23) 1) 23 = i+1 from index, live.count]
  split <;> exact .tail _ _ _ _

private theorem signTag (b : UInt8) :
    rv.mask (rv.signed 8 b.toNat) 255 = b.toNat ∧
    (rv.signedKey (2^64-65) < rv.signedKey (rv.signed 8 b.toNat) ↔
      ¬ (128 ≤ b.toNat ∧ b.toNat < 192)) :=
  (show ∀ d : Fin 256, rv.mask (rv.signed 8 d.val) 255 = d.val ∧
    (rv.signedKey (2^64-65) < rv.signedKey (rv.signed 8 d.val) ↔
      ¬ (128 ≤ d.val ∧ d.val < 192)) by decide +kernel) ⟨b.toNat, b.toNat_lt⟩

theorem SelectCode.fetch (code : SelectCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+62) w m)
    (live : Live domain v w pc m i n) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (sel::bs)) :
    let a := OperandReader.advance (v 11) len (sel::bs) 1 m
    ∃ t, Live domain v t pc a i n ∧ t 11 = sel.toNat ∧
      Link.AtPC text domain s (fuel+3+7)
        (if 128 ≤ sel.toNat ∧ sel.toNat < 192 then start+72 else start+133) t a := by
  intro a
  let pos := len-(sel::bs).length
  let r := put (put w 11 len) 10 pos
  have left := input.remaining
  have := input.fits
  have := input.room
  have := input.range
  have apart := input.separate
  have earlier : pos < len := by unfold pos; simp only [List.length_cons] at *; omega
  have next : Link.AtPC text domain s (fuel+3) (start+65) r m := by
    apply hit.then_segment image (by decide)
    rw [code.check, live.reader, show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => header k (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun k lo hi => header k (by omega) (by omega)) input.pos ?_
    dsimp only
    rw [if_neg (Nat.ne_of_lt earlier)]
    exact Link.Reaches.tail _ _ _ _
  let t := readTag rv r p sel.toNat
  obtain ⟨byte, branch⟩ := signTag sel
  refine ⟨t, live.keep ?_ ?_, byte, ?_⟩
  · unfold t readTag r
    iterate 6 refine Preserved.trans ?_ (Preserved.put_reg _ _ _ rfl)
    exact Preserved.put_reg _ _ _ rfl
  · exact fun k _ hi => store_outside _ _ _ _ _ (by omega)
  apply next.then_segment image (by decide)
  rw [code.select, show r 20 = v 11 from live.reader, show r 10 = pos from rfl,
    show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus pos 1 = pos+1 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => header k lo (by omega)) input.data ?_
  refine Link.Reaches.store rfl ?_
  rw [show rv.plus p pos = p+pos from Nat.mod_eq_of_lt (by omega),
    show rv.plus (p+pos) 0 = p+pos from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => wire k (by omega) (by omega))
    ((read_disjoint _ _ _ _ _ _ (by omega)).trans input.head) ?_
  dsimp only
  rw [show r 26 = 2^64-65 from live.cutoff,
    show readTag rv r p sel.toNat 10 = rv.signed 8 sel.toNat from rfl]
  by_cases plural : 128 ≤ sel.toNat ∧ sel.toNat < 192
  · rw [if_neg (fun yes => branch.mp yes plural), if_pos plural]
    exact .tail _ _ _ _
  rw [if_pos (branch.mpr plural), if_neg plural]
  exact .tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
