import ExecSegmentSelectCode
import RegScript.RV.Verifier.OperandReader

/-! Check the loop counter, advance the reader exactly once and
  pass the next selector to the append function. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {text : List Nat} {pc start fuel p len i n : Nat} {sel : UInt8} {bs : Bytes} {route : Route} {appendPC : Nat}

theorem Live.update (h : Live route domain v w pc m i n)
    (regs : Preserved w u) (same : ∀ k, route.form.base v+route.form.delta+8 ≤ k → k < v 2 → a k = m k)
    {j : Nat} (now : readLE a 8 (route.form.base v+route.form.delta) = j) :
    Live route domain v u pc a i j := by
  exact ⟨h.toFrame.keep regs same,
    (regs 8 rfl).trans h.machine, (regs 9 rfl).trans h.dest,
    (regs _ (by cases route <;> rfl)).trans h.count,
    (regs _ (by cases route <;> rfl)).trans h.parts,
    (regs _ (by cases route <;> rfl)).trans h.reader, now⟩

theorem Live.keep (h : Live route domain v w pc m i n)
    (regs : Preserved w u) (same : ∀ k, route.form.base v ≤ k → k < v 2 → a k = m k) :
    Live route domain v u pc a i n := by
  have := h.stack.top route.form
  have := route.form.bounds
  exact h.update regs (fun _ lo hi => same _ (by omega) hi)
    ((read_same _ _ fun _ lo hi => same _ (by omega) (by omega)).trans h.total)

theorem SelectCode.advance (code : SelectCode (loadLinked text 0) start appendPC route)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+39) w m)
    (live : Live route domain v w pc m i n) (bound : v 14 ≤ 64) (more : i < v 14) :
    ∃ u, Live route domain v u pc m (i+1) n ∧ Link.AtPC text domain s (fuel+2)
      (if i+1 = v 14 then start+41 else start+25) u m := by
  have index : rv.addWord (w route.count) (2^64-1) = v 14 - (i+1) := by
    rw [live.count]
    have dec := (show ∀ j : Fin 64, rv.addWord (j.val+1) (2^64-1) = j.val by
      decide +kernel) ⟨v 14 - (i+1), by omega⟩
    rw [show v 14 - i = (v 14 - (i+1))+1 by omega]
    exact dec
  refine ⟨put w route.count (v 14 - (i+1)), ?_, ?_⟩
  · cases route <;> exact ⟨live.toFrame.put _ _ (by decide), live.machine, live.dest,
      rfl, live.parts, live.reader, live.total⟩
  apply hit.then_segment image (by decide)
  rw [code.step, index]
  dsimp only
  split <;> split <;> first | omega | exact .tail _ _ _ _

theorem SelectCode.fetch (code : SelectCode (loadLinked text 0) start appendPC route) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+25) w m)
    (live : Live route domain v w pc m i n) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (sel::bs)) :
    let a := OperandReader.advance (v 11) len (sel::bs) 1 m
    ∃ t, Live route domain v t pc a i n ∧ t 11 = sel.toNat ∧
      Link.AtPC text domain s (fuel+3+5)
        (start+33) t a := by
  intro a
  let pos := len-(sel::bs).length
  let r := put (put w 11 len) 10 pos
  have left := input.remaining
  have := input.fits
  have := input.room
  have := input.range
  have apart := input.separate
  have earlier : pos < len := by unfold pos; simp only [List.length_cons] at *; omega
  have next : Link.AtPC text domain s (fuel+3) (start+28) r m := by
    apply hit.then_segment image (by decide)
    rw [code.check, live.reader, show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => header k (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun k lo hi => header k (by omega) (by omega)) input.pos ?_
    dsimp only
    rw [if_neg (Nat.ne_of_lt earlier)]
    exact Link.Reaches.tail _ _ _ _
  let t := readTag rv r p sel.toNat
  refine ⟨t, live.keep ?_ ?_, rfl, ?_⟩
  · unfold t readTag r
    iterate 5 refine Preserved.trans ?_ (Preserved.put_reg _ _ _ rfl)
    exact Preserved.put_reg _ _ _ rfl
  · exact fun k _ hi => store_outside _ _ _ _ _ (by omega)
  apply next.then_segment image (by decide)
  rw [code.select, show r route.reader = v 11 by cases route <;> exact live.reader, show r 10 = pos from rfl,
    show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus pos 1 = pos+1 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => header k lo (by omega)) input.data ?_
  refine Link.Reaches.store rfl ?_
  rw [show rv.plus p pos = p+pos from Nat.mod_eq_of_lt (by omega),
    show rv.plus (p+pos) 0 = p+pos from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => wire k (by omega) (by omega))
    ((read_disjoint _ _ _ _ _ _ (by omega)).trans input.head) ?_
  exact .tail _ _ _ _

theorem SelectCode.invoke (code : SelectCode (loadLinked text 0) start appendPC route)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+33) w m)
    (live : Live route domain v w pc m i n) (tag : w 11 = sel.toNat) :
    ∃ t, Live route domain v t pc m i n ∧ t 1 = address (start+38) ∧ t 10 = v 10 ∧
      t 11 = sel.toNat ∧ t 12 = v 12 ∧ t 13 = route.form.base v+route.form.delta ∧
      Link.AtPC text domain s (fuel+3+2) appendPC t m := by
  have next := hit.then_tail image (by decide) (code.args rv w)
  have call := next.then_tail image (by decide) (RV64.Replay.direct_call code.call _)
  have := live.stack.top route.form
  have := route.form.bounds
  have := live.stack.fits 2
  let t := appendArgs rv route w
  have nextLive : Live route domain v t pc m i n := by
    refine live.keep ?_ (fun _ _ _ => rfl)
    unfold t appendArgs
    iterate 2 refine Preserved.trans ?_ (Preserved.put_reg _ _ _ rfl)
    exact Preserved.put_reg _ _ _ rfl
  refine ⟨put t 1 (address (start+38)), ?_, rfl, ?_, tag, ?_, ?_, call⟩
  · cases route <;> exact ⟨nextLive.toFrame.put _ _ (by decide), nextLive.machine,
      nextLive.dest, nextLive.count, nextLive.parts, nextLive.reader, nextLive.total⟩
  · change rv.plus (w 8) 0 = _
    rw [live.machine]; exact Nat.mod_eq_of_lt (live.stack.fits 10)
  · change rv.plus (w route.parts) 0 = _
    rw [live.parts]; exact Nat.mod_eq_of_lt (live.stack.fits 12)
  change rv.plus (w 2) route.form.delta = _
  rw [live.sp]; exact Nat.mod_eq_of_lt (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
