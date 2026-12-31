import Zstd.Paged.Entry
import ZstdDecodeVerifier
import ZstdDecodeRun
import ZstdResident

/-! The common P2 decoder has a 256-byte stack frame below Output.
    Its callee-save area is disjoint from Frame, Input and Literals. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def base (w : Registers) := w 2-256

structure Context (domain : Nat → Prop) (mode : Mode) (v w : Registers) : Prop where
  outer : Entry domain mode v
  args : Arguments mode v w
  fits : ∀ i, w i < 2^64
  cap : Capacity (v 14)
  room : 256 ≤ w 2
  stack : Mapped domain 256 (base w)

structure Input (domain : Nat → Prop) (mode : Mode) (v : Registers)
    (m : RAM) (body : List Byte) : Prop where
  len : v 12 = body.length
  endPtr : v 11+body.length < 2^64
  above : v 11 ≠ 0 → v 2 ≤ v 11
  apart : v 11 ≠ 0 → mode = .plan → v 11+body.length ≤ v 15 ∨ v 15+2*pages (v 14) ≤ v 11
  mapped : v 11 ≠ 0 → Mapped domain body.length (v 11)
  bytes : v 11 ≠ 0 → ∀ i b, body[i]? = some b → (m (v 11 + i)).toNat = b.toNat

structure Fixed (w t : Registers) : Prop where
  sp : t 2 = base w
  keep : ∀ i, volatile i = false → i ≠ 2 → i ∉ decodeSlots.map Prod.fst → t i = w i

structure Frame (v w : Registers) (a z : RAM) : Prop where
  saved : ∀ x ∈ decodeSlots, readLE z 8 (base w+x.2) = w x.1
  caller : ∀ i, w 13+184 ≤ i → i < v 2 → z i = a i

def BackAt (domain : Nat → Prop) (mode : Mode) (v w : Registers)
    (a z : RAM) (value : Nat) (s : Cpu) :=
  ∃ k r, Preserved w r ∧ r 10 = value ∧ (∀ i, w 13+184 ≤ i → i < v 2 → z i = a i) ∧
    Link.AtPC text domain s k mode.ret r z

def Back (domain : Nat → Prop) (mode : Mode) (v w : Registers)
    (a : RAM) (value : Nat) (s : Cpu) :=
  ∃ k r z, Preserved w r ∧ r 10 = value ∧ (∀ i, w 13+184 ≤ i → i < v 2 → z i = a i) ∧
    Link.AtPC text domain s k mode.ret r z

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}

theorem context (h : Entry domain mode v) (call : Call domain mode v m w a)
    (hit : Link.AtPC text domain s fuel ZstdPC.decode w a)
    (room : 256 ≤ w 2) (stack : Mapped domain 256 (base w)) : Context domain mode v w := by
  refine ⟨h, call.toArguments, ?_, call.valid.1, room, stack⟩
  obtain ⟨_, _, ready, _⟩ := hit
  intro i
  by_cases phys : 0 < i ∧ i < 32
  · obtain ⟨word,eq,_⟩ := ready.gprs ⟨i-1, by omega⟩
    change word.toNat = w (i-1+1) at eq
    rw [Nat.sub_add_cancel phys.1] at eq
    rw [← eq]
    exact word.isLt
  rw [call.fixed i (by simp [volatile]; omega) (by omega)
    (by cases mode <;> simp [Mode.slots,visitSlots,planSlots] <;> omega)]
  exact h.fits i

theorem Context.top (ctx : Context domain mode v w) : base w+256 = w 2 :=
  Nat.sub_add_cancel ctx.room

theorem Context.bounds (ctx : Context domain mode v w) :
    w 2 ≤ w 13 ∧ w 13+184 ≤ v 2 ∧ v 2 < 2^64 := by
  rw [ctx.args.sp, ctx.args.out]
  exact ⟨Nat.le_add_right ..,ctx.outer.record.2,ctx.outer.fits 2⟩

theorem Context.output (ctx : Context domain mode v w) : Mapped domain 184 (w 13) :=
  ctx.args.out.symm ▸ ctx.outer.record.1

theorem Context.add (ctx : Context domain mode v w) (n : Nat) (inRange : n ≤ 256) :
    rv.plus (base w) n = base w+n := by
  have := ctx.top
  have := ctx.fits 2
  exact Nat.mod_eq_of_lt (by omega)

theorem Fixed.update {i x : Nat} (fixed : Fixed w t)
    (allowed : i ∈ decodeSlots.map Prod.fst ∨ volatile i = true) : Fixed w (put t i x) := by
  refine ⟨?_, ?_⟩
  · rw [put, if_neg (by intro eq; subst i; exact (by decide : ¬ (2 ∈ decodeSlots.map Prod.fst ∨ volatile 2 = true)) allowed), fixed.sp]
  intro j q ne free
  rw [put, if_neg (by intro eq; subst i; simp [q,free] at allowed)]
  exact fixed.keep j q ne free

theorem Fixed.call (fixed : Fixed w t) (hold : Restores t u) : Fixed w u := by
  refine ⟨(hold 2 (by decide) rfl).trans fixed.sp, ?_⟩
  intro i q ne free
  have other : i ≠ 1 := by simp [decodeSlots] at free; omega
  exact (hold i other q).trans (fixed.keep i q ne free)

theorem Frame.keep (frame : Frame v w a m)
    (localBytes : ∀ i, base w+152 ≤ i → i < w 2 → z i = m i)
    (outer : ∀ i, w 13+184 ≤ i → i < v 2 → z i = m i)
    (room : 256 ≤ w 2) : Frame v w a z := by
  refine ⟨?_, fun i lo hi => (outer i lo hi).trans (frame.caller i lo hi)⟩
  intro x mem
  have top : base w+256 = w 2 := Nat.sub_add_cancel room
  have := decodeInside x mem
  have := (show ∀ y ∈ decodeSlots, 152 ≤ y.2 by decide) x mem
  exact (read_same _ _ (fun i lo hi => localBytes i (by omega) (by omega))).trans
    (frame.saved x mem)

theorem Frame.popAt (frame : Frame v w a z) (ctx : Context domain mode v w)
    (fixed : Fixed w t) (hit : Link.AtPC text domain s fuel (ZstdPC.decode+127) t z) :
    BackAt domain mode v w a z (t 10) s := by
  have saved : ∀ x ∈ decodeSlots, x.2+8 ≤ 256 ∧ Mapped domain 8 (t 2+x.2) ∧
      readLE z 8 (t 2+x.2) = w x.1 := by
    intro x mem
    have := decodeInside x mem
    rw [fixed.sp]
    exact ⟨this, fun i lo hi => ctx.stack i (by omega) (by omega), frame.saved x mem⟩
  obtain ⟨r,hold,result,back⟩ := zstd_decode.pop.run verifier_image hit
    (by rw [fixed.sp,ctx.top]) (ctx.fits 2) ctx.args.link
    (by decide) (by decide) (by decide) fixed.keep saved
  exact ⟨_,r,hold,result,frame.caller,back⟩

theorem Frame.rejectAt (frame : Frame v w a z) (ctx : Context domain mode v w)
    (fixed : Fixed w t) (hit : Link.AtPC text domain s fuel (ZstdPC.decode+126) t z) :
    BackAt domain mode v w a z 0 s :=
  frame.popAt ctx (fixed.update (by decide : 10 ∈ decodeSlots.map Prod.fst ∨ volatile 10 = true))
    (hit.then_tail verifier_image (by decide) (zstd_decode.reject _ _))

theorem BackAt.forget {value : Nat} (back : BackAt domain mode v w a z value s) :
    Back domain mode v w a value s := by
  obtain ⟨k,r,hold,result,live,hit⟩ := back
  exact ⟨k,r,z,hold,result,live,hit⟩

theorem Frame.pop (frame : Frame v w a z) (ctx : Context domain mode v w)
    (fixed : Fixed w t) (hit : Link.AtPC text domain s fuel (ZstdPC.decode+127) t z) :
    Back domain mode v w a (t 10) s :=
  (frame.popAt ctx fixed hit).forget

theorem Frame.reject (frame : Frame v w a z) (ctx : Context domain mode v w)
    (fixed : Fixed w t) (hit : Link.AtPC text domain s fuel (ZstdPC.decode+126) t z) :
    Back domain mode v w a 0 s :=
  (frame.rejectAt ctx fixed hit).forget

theorem Back.finish {value : Nat} (back : Back domain mode v w a value s)
    (ctx : Context domain mode v w) (call : Call domain mode v m w a)
    (link : v 1 = address pc) : ∃ z, Returned text domain v pc value z s := by
  obtain ⟨_,r,z,hold,eq,live,hit⟩ := back
  rw [← eq]
  exact ⟨z,call.finish ctx.outer link hit hold live⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
