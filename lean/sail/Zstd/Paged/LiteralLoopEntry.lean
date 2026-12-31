import Zstd.Huffman.EmitAdvanceReturn
import Zstd.Paged.LiteralLoopVerifier
import Zstd.Paged.MatchOutput

/-! Only the remaining count and fragment length vary at page
    boundaries. Spills protect the caller across memory and visitor calls. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}


structure Regs (w t : Registers) (left : Nat) : Prop extends Emit.Protected w t where
  count : t 8 = left
  desc : t 9 = w 12
  frame : t 18 = w 10
  output : t 19 = w 11
  one : t 21 = 1
  three : t 22 = 3
  limit : t 23 = 63
  bits : t 24 = 64
  offset : t 25 = 4096
  page : t 26 = 2048
  step : t 27 = 8

theorem Regs.update (r : Regs w t left)
    (same : ∀ i, i ≠ 1 → i ≠ 8 → i ≠ 20 → volatile i = false → u i = t i)
    (count : u 8 = n) : Regs w u n := by
  refine ⟨⟨(same 2 (by decide) (by decide) (by decide) rfl).trans r.stack,?_⟩,count,
    (same 9 (by decide) (by decide) (by decide) rfl).trans r.desc,
    (same 18 (by decide) (by decide) (by decide) rfl).trans r.frame,
    (same 19 (by decide) (by decide) (by decide) rfl).trans r.output,
    (same 21 (by decide) (by decide) (by decide) rfl).trans r.one,
    (same 22 (by decide) (by decide) (by decide) rfl).trans r.three,
    (same 23 (by decide) (by decide) (by decide) rfl).trans r.limit,
    (same 24 (by decide) (by decide) (by decide) rfl).trans r.bits,
    (same 25 (by decide) (by decide) (by decide) rfl).trans r.offset,
    (same 26 (by decide) (by decide) (by decide) rfl).trans r.page,
    (same 27 (by decide) (by decide) (by decide) rfl).trans r.step⟩
  intro i quiet ne free
  refine (same i ?_ ?_ ?_ quiet).trans (r.kept i quiet ne free)
  all_goals simp [Emit.slots] at free; omega

theorem Regs.keep (r : Regs w t left) (same : Restores t u) : Regs w u left :=
  r.update (fun i ne _ _ quiet => same i ne quiet) ((same 8 (by decide) rfl).trans r.count)

theorem entry (hit : Link.AtPC text domain s fuel ZstdPC.emit w m)
    (stack : Emit.CallStack domain w) (h : o.Layout domain) (st : o.Stored (Emit.saved w m))
    (ptr : w 11 = o.ptr) (paged : o.start ≠ 0) (live : w 13 ≠ 0) :
    ∃ u, Regs w u (w 13) ∧ Link.AtPC text domain s (fuel+30) (ZstdPC.emit+41) u (Emit.saved w m) := by
  have c : Emit.EntryCode code ZstdPC.emit := zstd_emit_entry
  have first := stack.save hit
  rw [if_neg live] at first
  let r := put (put w 2 (Emit.sp w)) 20 1
  let t := Emit.init rv r o.start
  change Link.AtPC text domain s (fuel+16) (ZstdPC.emit+16) r (Emit.saved w m) at first
  have second : Link.AtPC text domain s (fuel+22) (ZstdPC.emit+22) t (Emit.saved w m) := by
    have := h.recordTop
    apply first.then_segment verifier_image (k := 6) (by decide)
    change Link.Reaches domain (runSegment code _ _ _ _) _ _
    rw [c.tape,show r 11 = w 11 from rfl,ptr,
      show rv.plus o.ptr 16 = o.ptr+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.record i (by omega) (by omega)) st.start ?_
    dsimp only
    rw [if_neg paged]
    exact Link.Reaches.tail _ _ _ _
  refine ⟨constants rv t,⟨⟨rfl,?_⟩,Nat.mod_eq_of_lt (stack.fits 13),Nat.mod_eq_of_lt (stack.fits 12),
    Nat.mod_eq_of_lt (stack.fits 10),Nat.mod_eq_of_lt (stack.fits 11),rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    second.then_tail verifier_image (by decide) (zstd_paged_literal_loop.setup rv t)⟩
  intro i quiet ne free
  have other : i ≠ 10 := by simp [volatile] at quiet; omega
  simp [Emit.slots] at free
  simp only [constants,t,Emit.init,r,put,ne,other,free,↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
