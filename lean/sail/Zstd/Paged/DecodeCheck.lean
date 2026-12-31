import Zstd.Paged.DecodeState

/-! Execute the common decoder's entry guards and prepare the
    stack-local input record passed to the prefix reader. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def setup (v w : Registers) (a : RAM) :=
  let saved := applyStores (Spill.saves w (base w) decodeSlots) a
  storeLE (storeLE saved 8 (base w+136) (v 11)) 8 (base w+144) (v 12)

structure ReaderRegs (v w t : Registers) : Prop extends Fixed w t where
  out : t 8 = w 13
  tape : t 9 = w 13+16
  work : t 18 = v 10

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}

theorem ReaderRegs.keepCall (regs : ReaderRegs v w t) (hold : Preserved t u) :
    ReaderRegs v w u := ⟨regs.toFixed.call (fun i _ => hold i), (hold 8 rfl).trans regs.out,
      (hold 9 rfl).trans regs.tape, (hold 18 rfl).trans regs.work⟩

theorem setup.above (ctx : Context domain mode v w) {i : Nat} (above : w 2 ≤ i) :
    setup v w a i = a i := by
  have := ctx.top
  rw [setup, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  apply Spill.untouched_byte
  intro x mem
  have := decodeInside x mem
  omega

theorem setup.frame (ctx : Context domain mode v w) : Frame v w a (setup v w a) := by
  refine ⟨?_,fun i lo hi => setup.above ctx (by have := ctx.bounds; omega)⟩
  intro x mem
  have := (show ∀ y ∈ decodeSlots, 152 ≤ y.2 by decide) x mem
  refine Eq.trans (read_same _ _ ?_) (Link.saved_words (size := 256) (base := base w)
    (m := a) ctx.fits decodeInside (by decide) x mem)
  intro i lo hi
  rw [setup, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem toReader (ctx : Context domain mode v w) (call : Call domain mode v m w a)
    (hit : Link.AtPC text domain s fuel ZstdPC.decode w a) :
    (v 10 = 0 ∨ v 13 = 0) ∧ Back domain mode v w a 0 s ∨
    v 10 ≠ 0 ∧ v 13 ≠ 0 ∧ ∃ t, ReaderRegs v w t ∧ t 1 = address (ZstdPC.decode+28) ∧
      t 10 = base w+136 ∧ t 11 = w 13+16 ∧
      Link.AtPC text domain s (fuel+28) ZstdPC.readPrefix t (setup v w a) := by
  have code : DecodeCode (loadLinked text 0) ZstdPC.decode ZstdPC.readPrefix := zstd_decode
  have := ctx.fits 2
  have := ctx.top
  have := ctx.bounds
  have cap := ctx.cap
  unfold Capacity at cap
  have frame := setup.frame (a := a) ctx
  have move : rv.plus (w 2) (2^64-256) = base w := by
    change (w 2+(2^64-256)) % 2^64 = _
    omega
  let r := put w 2 (base w)
  have fixed : Fixed w r := by
    refine ⟨rfl, ?_⟩
    intro i _ ne _
    simp only [r, put, ne, ↓reduceIte]
  have enter : Link.AtPC text domain s (fuel+17)
      (if v 10 = 0 then ZstdPC.decode+127 else ZstdPC.decode+17) r (setup v w a) := by
    apply hit.then_segment verifier_image (k := 17) (by decide)
    rw [code.enter, move, call.body, call.len, call.work]
    dsimp only
    rw [ctx.add 136 (by decide), ctx.add 144 (by decide)]
    apply Link.Reaches.save (size := 256) (by omega) decodeInside
    apply Link.Reaches.store rfl
    apply Link.Reaches.store rfl
    split <;> exact Link.Reaches.tail _ _ _ _
  split at enter
  · rename_i null
    have back := frame.pop ctx fixed enter
    rw [show r 10 = 0 from call.work.trans null] at back
    exact .inl ⟨.inl null, back⟩
  rename_i work
  let b := put (put r 8 (w 13)) 11 (v 13)
  have output : Link.AtPC text domain s (fuel+20)
      (if v 13 = 0 then ZstdPC.decode+126 else ZstdPC.decode+20) b (setup v w a) := by
    apply enter.then_segment verifier_image (k := 3) (by decide)
    rw [code.output, show r 13 = w 13 from rfl,
      show rv.plus (w 13) 0 = w 13 from Nat.mod_eq_of_lt (by omega)]
    have load : readLE (setup v w a) 8 (w 13) = v 13 :=
      (read_same _ _ (fun _ lo hi => setup.above ctx (by omega))).trans call.fields.base
    refine Link.Reaches.load (fun i lo hi => ctx.output i lo (by omega)) load ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  split at output
  · rename_i null
    have hold : Fixed w b := (fixed.update (by decide)).update (by decide)
    exact .inl ⟨.inr null, frame.reject ctx hold output⟩
  rename_i dst
  let c := put b 11 (v 14)
  have width : Link.AtPC text domain s (fuel+22) (ZstdPC.decode+22) c (setup v w a) := by
    apply output.then_segment verifier_image (k := 2) (by decide)
    rw [code.size, show b 8 = w 13 from rfl,
      show rv.plus (w 13) 12 = w 13+12 from Nat.mod_eq_of_lt (by omega)]
    have load : readLE (setup v w a) 4 (w 13+12) = v 14 :=
      (read_same _ _ (fun _ lo hi => setup.above ctx (by omega))).trans call.fields.size
    refine Link.Reaches.load (fun i lo hi => ctx.output i (by omega) (by omega)) load ?_
    dsimp only
    rw [show rv.signed 32 (v 14) = v 14 from if_pos (by omega), if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  let t := put (prefixRegs rv c) 1 (address (ZstdPC.decode+28))
  have next := width.then_tail verifier_image (by decide) (code.prepare _ _)
  have tape : rv.plus (w 13) 16 = w 13+16 := Nat.mod_eq_of_lt (by omega)
  have kept : Fixed w t := by
    unfold t prefixRegs c b
    repeat first | exact fixed | refine Fixed.update ?_ (by decide)
  refine .inr ⟨work, dst, t, ⟨kept, rfl, tape, ?_⟩, rfl, ctx.add 136 (by decide), ?_,
    next.then_tail verifier_image (by decide) (Replay.direct_call code.call _)⟩
  · change rv.plus (w 10) 0 = _
    rw [call.work]
    exact Nat.mod_eq_of_lt (ctx.outer.fits 10)
  change rv.plus (rv.plus (w 13) 16) 0 = _
  rw [tape]
  exact Nat.mod_eq_of_lt (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
