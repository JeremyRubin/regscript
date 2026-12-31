import Zstd.Paged.DecodeWireAdvance
import Zstd.Paged.DecodeWireEmit

/-! Induction on the P2 block budget. Each recursive call starts at
    the actual linked loop head with the exact wire input suffix,
    replay state, and entropy state of its predecessor. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {o : Output} {start count x : Nat} {input : ByteArray} {aux : Carry}
  {seed b : RAM} {c : Zstd.Cursor} {out made : Zstd.Bytes} {block : Zstd.Decoded}

theorem wireLoop (ctx : Context domain mode v w)
    (space : Space domain v w o start input) (stable : Stable w o aux)
    (exec : RunsCompressed domain v w o start input aux seed a)
    (frame : Frame v w a z) (act : Active o start input aux seed z c out)
    (loop : Loop w t (start+c.offset) (input.size-c.offset) count) (small : count ≤ 4000000)
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+64) t z) :
    ThroughPages domain o.visit o.arg
      (Outcome domain mode v w a o seed z out (run o input c out count)) s := by
  induction count generalizing s fuel t z c out with
  | zero =>
    apply (wireStep ctx space stable frame act exec loop small hit (aux := aux)).map
    rintro back ds (⟨_,_,ret⟩ | ⟨ok,_⟩)
    · exact ret
    exact False.elim (ok.1.1 rfl)
  | succ count ih =>
    let x := readLE z 3 (start+c.offset)
    apply (wireStep ctx space stable frame act exec loop small hit (aux := aux)).bind
    rintro back ds (⟨bad,_,ret⟩ | ⟨_,b,status,pos,frame',_,effect,next⟩)
    · rw [← space.size] at bad
      rw [run.invalid act (x := x) rfl bad]
      exact .done ret
    unfold WireEffect at effect
    cases h : one o input c out with
    | none =>
      rw [h] at effect
      rw [Continue,if_pos (show status = 0 from effect)] at next
      rw [run.failed h]
      exact .done next
    | some pair =>
      obtain ⟨block,made⟩ := pair
      rw [h] at effect
      obtain ⟨rfl,rfl,active,stream,marked⟩ := effect
      obtain ⟨_,offset,_,complete,len⟩ := act.checked (count := count) (x := x) rfl h
      rw [run.accepted act (x := x) rfl h]
      rw [Continue,if_neg (by decide : (1 : Nat) ≠ 0)] at next
      by_cases more : x%2 = 0
      · rw [if_pos more] at next ⊢
        obtain ⟨k,u,again,atLoop⟩ := next
        have exactLoop : Loop w u (start+block.next.offset) (input.size-block.next.offset) count := by
          rw [offset,Nat.sub_add_eq,Nat.sub_add_eq,← Nat.add_assoc,← Nat.add_assoc]
          exact again
        apply (ih frame' active exactLoop (by omega) atLoop).map
        intro final tail rest
        exact rest.cons stream marked complete len
      rw [if_neg more,← space.size] at next
      rw [if_neg more]
      apply ThroughPages.done
      split
      · rename_i success
        rw [decide_eq_true success] at next
        rw [List.append_nil]
        exact ⟨b,next,success.2,active.history,stream,marked⟩
      · rename_i failure
        rw [decide_eq_false failure] at next
        exact next.forget

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
