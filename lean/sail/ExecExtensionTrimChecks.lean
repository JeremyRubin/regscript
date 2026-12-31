import ExecExtensionTrimUpdate

namespace RegScript.RV64.SailProof.ExtensionOp.Trim

noncomputable section

open Verifier

set_option maxRecDepth 512
set_option maxHeartbeats 140000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {rowPtr first cap count front back pool banks id : Nat} {values : UInt8 → Option Bytes}


private theorem minus (pre : front ≤ count) (bound : count < 2^64) :
    rv.minus count front = count-front := by
  change (count+2^64-front)%2^64 = count-front
  rw [show count+2^64-front = count-front+2^64 by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem Code.backCheck (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+36) w a)
    (h : State domain v w pc p len m a bs)
    (bank : Bank domain v rowPtr first cap count m) (apart : rowPtr+24 ≤ p ∨ p+len ≤ rowPtr)
    (target : w 18 = rowPtr) (n : w 14 = count) (f : w 13 = front)
    (b : readLE a 8 (Nested.base v 48) = back) (pre : front ≤ count) :
    Result text domain s v pc p len rowPtr m bs (checked first cap count front back) := by
  have := h.stack.top
  have := h.fits
  have := bank.live
  have := bank.limit
  let t := put (put w 10 back) 11 (count-front)
  have delta : rv.minus (w 14) (w 13) = count-front := by
    rw [n,f]
    exact minus pre (Nat.lt_of_le_of_lt (Nat.le_trans bank.live bank.limit) (by decide))
  have held : Preserved w t := (Preserved.put_reg w 10 back rfl).trans
    (.put_reg _ 11 (count-front) rfl)
  have next : Link.AtPC text domain s (fuel+3)
      (if count-front ≥ back then start+48 else start+39) t a := by
    apply hit.then_segment image (by decide)
    rw [code.backLimit,h.sp,show rv.plus (Nested.base v 48) 0 = Nested.base v 48
      from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (h.stack.range (n := 8) (i := Nested.base v 48) (by omega) (by omega)) b ?_
    dsimp only
    rw [delta]
    change Link.Reaches _ (if count-front ≥ back then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases post : back ≤ count-front
  · rw [if_pos post] at next
    exact code.updateRow image next (h.after held) bank apart target n f rfl pre post
  rw [if_neg post] at next
  rw [checked, if_neg (fun and => post and.2)]
  exact code.rejecting image next (h.after held)

theorem Code.limits (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+33) w a)
    (h : State domain v w pc p len m a bs)
    (bank : Bank domain v rowPtr first cap count m) (apart : rowPtr+24 ≤ p ∨ p+len ≤ rowPtr)
    (target : w 18 = rowPtr) (f : readLE a 8 (Nested.base v 48+8) = front)
    (b : readLE a 8 (Nested.base v 48) = back) :
    Result text domain s v pc p len rowPtr m bs (checked first cap count front back) := by
  have := h.stack.top
  have := h.fits
  have := bank.room
  let t := put (put w 13 front) 14 count
  have held : Preserved w t := (Preserved.put_reg w 13 front rfl).trans (.put_reg _ 14 count rfl)
  have next : Link.AtPC text domain s (fuel+3)
      (if count < front then start+39 else start+36) t a := by
    apply hit.then_segment image (by decide)
    rw [code.frontLimit,h.sp,show rv.plus (Nested.base v 48) 8 = Nested.base v 48+8
      from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (h.stack.range (n := 8) (i := Nested.base v 48+8) (by omega) (by omega)) f ?_
    rw [target,show rv.plus rowPtr 12 = rowPtr+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => bank.mapped k (by omega) (by omega))
      (bank.keep h.same).length ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases over : count < front
  · rw [if_pos over] at next
    rw [checked, if_neg (fun and => Nat.not_le_of_lt over and.1)]
    exact code.rejecting image next (h.after held)
  rw [if_neg over] at next
  exact code.backCheck image next (h.after held) bank apart target rfl rfl b (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Trim
