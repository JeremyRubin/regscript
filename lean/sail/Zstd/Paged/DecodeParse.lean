import Zstd.Paged.DecodeCheck

/-! The prefix leaf may modify both the Input cursor and Output.tape
    on failure. Neither write overlaps the caller's saved registers. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def parsed (v w : Registers) (a : RAM) (body : List Byte) :=
  applyStores (RVPrefix.events body (base w+136) (w 13+16) (v 11)) (setup v w a)

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}

structure Parsed (v w : Registers) (a : RAM) (body : List Byte) : Prop where
  work : v 10 ≠ 0
  output : v 13 ≠ 0
  result : prefixResult (v 11) body = v 14
  frame : Frame v w a (parsed v w a body)
  keep : ∀ i, w 2 ≤ i → (i < w 13+16 ∨ w 13+24 ≤ i) → parsed v w a body i = a i

theorem read (ctx : Context domain mode v w) (call : Call domain mode v m w a)
    (source : Input domain mode v m body)
    (hit : Link.AtPC text domain s fuel ZstdPC.readPrefix t (setup v w a))
    (link : t 1 = address (ZstdPC.decode+28)) (cursor : t 10 = base w+136) (out : t 11 = w 13+16) :
    (∀ i, (i < base w+136 ∨ base w+152 ≤ i) → (i < w 13+16 ∨ w 13+24 ≤ i) →
      parsed v w a body i = setup v w a i) ∧
    ∃ u, Preserved t u ∧ u 10 = prefixResult (v 11) body ∧
      Link.AtPC text domain s (fuel+81) (ZstdPC.decode+28) u (parsed v w a body) := by
  have := ctx.bounds
  have := ctx.top
  have addr : readLE (setup v w a) 8 (base w+136) = v 11 := by
    unfold setup
    dsimp only
    refine Eq.trans (read_same _ _ fun i lo hi =>
      store_outside _ 8 (base w+144) (v 12) i (by omega)) (read_store _ _ _ _ (ctx.outer.fits 11))
  have record : Mapped domain 16 (base w+136) := fun i lo hi => ctx.stack i (by omega) (by omega)
  by_cases null : v 11 = 0
  · have proof := RVPrefix.call_read_prefix t body (ptr := base w+136) (tape := w 13+16)
      (by omega) (by omega) source.endPtr
    rw [RV64.call,put_same cursor,put_same out,RVPrefix.events.eq_def,if_pos null] at proof
    unfold parsed
    rw [RVPrefix.events.eq_def,if_pos null]
    obtain ⟨cpu,steps,entry,ram⟩ := hit
    have ok : consistent [.read 8 (base w+136) (v 11)] (setup v w a) := ⟨addr,trivial⟩
    obtain ⟨u,kept,val,last,more,done⟩ := zstd_prefix.invoke entry ram link proof ok
      (by intro n p value mem; simp only [List.mem_singleton,Event.read.injEq] at mem
          obtain ⟨rfl,rfl,_⟩ := mem
          exact fun i lo hi => record i lo (by omega))
    exact ⟨fun _ _ _ => rfl,u,kept,val,last,steps.append more,done⟩
  have := source.above null
  have len : readLE (setup v w a) 8 (base w+136+8) = body.length :=
    (read_store _ _ _ _ (ctx.outer.fits 12)).trans source.len
  have backing : ∀ i b, body[i]? = some b → (setup v w a (v 11 + i)).toNat = b.toNat := by
    intro i b mem
    have := (List.getElem?_eq_some_iff.mp mem).choose
    rw [setup.above ctx (by omega), call.outside _ (.inr (by omega))
      (fun plan => by have := source.apart null plan; omega), source.bytes null i b mem]
  exact runPrefix zstd_prefix hit link cursor out (by omega) (by omega)
    source.endPtr (by omega) (by omega) (by omega) record (source.mapped null) addr len backing

theorem parse (ctx : Context domain mode v w) (call : Call domain mode v m w a)
    (source : Input domain mode v m body) (hit : Link.AtPC text domain s fuel ZstdPC.decode w a) :
    (v 10 = 0 ∨ v 13 = 0 ∨ prefixResult (v 11) body ≠ v 14) ∧ Back domain mode v w a 0 s ∨
    Parsed v w a body ∧ ∃ t, ReaderRegs v w t ∧ t 10 = v 14 ∧
      Link.AtPC text domain s (fuel+111) (ZstdPC.decode+30) t (parsed v w a body) := by
  have code : DecodeCode (loadLinked text 0) ZstdPC.decode ZstdPC.readPrefix := zstd_decode
  have := ctx.bounds
  have := ctx.top
  have := ctx.cap.2
  rcases toReader ctx call hit with ⟨bad, back⟩ | ⟨work,dst,t,regs,link,p,out,started⟩
  · exact .inl ⟨by omega,back⟩
  obtain ⟨keep,u,same,result,reached⟩ := read ctx call source started link p out
  have frame : Frame v w a (parsed v w a body) :=
    (setup.frame ctx).keep (fun i lo hi => keep i (.inr lo) (by omega))
      (fun i lo hi => keep i (by omega) (by omega)) ctx.room
  have rest : ∀ i, w 2 ≤ i → (i < w 13+16 ∨ w 13+24 ≤ i) → parsed v w a body i = a i :=
    fun i lo hi => (keep i (by omega) hi).trans (setup.above ctx lo)
  have size : readLE (parsed v w a body) 4 (w 13+12) = v 14 :=
    (read_same _ _ (fun i lo hi => rest i (by omega) (by omega))).trans call.fields.size
  have localRegs := regs.keepCall same
  have compared : Link.AtPC text domain s (fuel+111)
      (if prefixResult (v 11) body ≠ v 14 then ZstdPC.decode+126 else ZstdPC.decode+30)
      (put u 11 (v 14)) (parsed v w a body) := by
    apply reached.then_segment verifier_image (k := 2) (by decide)
    rw [code.compare, localRegs.out,
      show rv.plus (w 13) 12 = w 13+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => ctx.output i (by omega) (by omega)) size ?_
    dsimp only
    rw [show rv.signed 32 (v 14) = v 14 from if_pos (by omega), result]
    split <;> exact Link.Reaches.tail _ _ _ _
  have finalRegs := localRegs.keepCall (Preserved.put_reg _ 11 (v 14) rfl)
  split at compared
  · rename_i mismatch
    exact .inl ⟨.inr (.inr mismatch),frame.reject ctx finalRegs.toFixed compared⟩
  rename_i ok
  exact .inr ⟨⟨work,dst,by omega,frame,rest⟩,_,finalRegs,result.trans (by omega),compared⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
