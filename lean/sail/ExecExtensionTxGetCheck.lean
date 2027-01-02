import ExecExtensionTxGetFrame

namespace RegScript.RV64.SailProof.ExtensionOp.TxGet

noncomputable section

open Verifier

set_option maxRecDepth 1200
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop}

open WalkBatch

variable {writer : Nat} {values : UInt8 → Option Bytes}


def accept (xs : Bytes) : Option Bytes :=
  if 520 < xs.length then none else some xs

theorem Code.writeValue (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+106) w a) (live : Live domain v w p len m a bs)
    (returned : Returned domain a (v 2+1240) data xs) (size : w 13 = xs.length) :
    Prepared text domain v p len start writer data m bs (some xs) s := by
  let t := put (put (put w 12 data) 10 (rv.plus (w 8) 0)) 11 (rv.plus (w 9) 0)
  have := live.fits
  have ready : Link.AtPC text domain s (fuel+3) (start+109) t a := by
    apply hit.then_segment image (by decide)
    rw [code.writerArgs,live.sp,show rv.plus (v 2) 1240 = v 2+1240 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (live.stack.range (n := 8) (i := v 2+1240)
      (by change v 2-48 ≤ _; omega) (by omega)) returned.ptr ?_
    exact Link.Reaches.tail domain (address (start+109)) t a
  let u := put t 1 (address (start+111))
  have call := ready.then_tail image (by decide) (Replay.direct_call code.commit _)
  have frame : Restores v u := by
    intro i ne quiet
    have : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 := by simp [volatile] at quiet; omega
    unfold u t put
    simp only [if_neg ne, if_neg this.1, if_neg this.2.1, if_neg this.2.2]
    exact live.held i ne quiet
  have argument : u 10 = v 8 := (Nat.mod_eq_of_lt (hit.fits 8 (by decide))).trans live.machine
  have dst : u 11 = v 9 := (Nat.mod_eq_of_lt (hit.fits 9 (by decide))).trans live.destination
  exact ⟨u,a,live.same,live.data,frame,rfl,argument,dst,rfl,size,returned.value,_,call⟩

theorem Code.check (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+103) w a) (live : Live domain v w p len m a bs)
    (returned : Returned domain a (v 2+1240) data xs)
    (zero : w 10 = 0) :
    Prepared text domain v p len start writer data m bs (accept xs) s := by
  let t := put (put w 13 xs.length) 11 520
  have := live.fits
  have next : Link.AtPC text domain s (fuel+3)
      (if 520 < xs.length then start+530 else start+106) t a := by
    apply hit.then_segment image (by decide)
    rw [code.size,live.sp,show rv.plus (v 2) 1248 = v 2+1248 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (live.stack.range (n := 8) (i := v 2+1248)
      (by change v 2-48 ≤ _; omega) (by omega)) returned.size ?_
    change Link.Reaches _ (if 520 < xs.length then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Preserved w t := (Preserved.put_reg w 13 xs.length rfl).trans (.put_reg _ 11 520 rfl)
  by_cases long : 520 < xs.length
  · rw [if_pos long] at next
    rw [accept,if_pos long]
    exact (live.after held).failure next zero
  rw [if_neg long] at next
  rw [accept,if_neg long]
  exact code.writeValue image next (live.after held) returned rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.TxGet
