import ExecExtensionLoadPathCopy

namespace RegScript.RV64.SailProof.ExtensionOp.LoadPath

noncomputable section

open Verifier

set_option maxRecDepth 1200
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}

open WalkBatch CSource.Charge

variable {arena banks pool rowPtr : Nat} {id : UInt8} {b : ReleaseDirectory.Bank}


variable {offset : Nat}

theorem Code.copyRun (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+378) w a)
    (live : Context domain v w pc rowPtr a)
    (src : Copy domain v pool arena rowPtr offset data a xs) (size : w 12 = xs.length)
    (same : ∀ i, scratch v i → a i = receipt v m (bodyCost work (VM.units xs.length)) i)
    (separate : data+xs.length ≤ base v+1240 ∨ base v+1256 ≤ data) :
    Link.ThroughMemory text domain
      (Done text domain v pc start m work rowPtr (arena+offset) data (some xs)) s := by
  obtain ⟨u,call,active,args,dest,source,amount⟩ := code.copyStart image hit live src size
  refine .copy call args ?_
  intro cpu t ready mem held
  rw [dest,source,amount] at mem
  let z := Link.moveBytes a (arena+offset) data xs.length
  have := src.limit
  have := src.away
  have := live.stack.top
  have := live.stack.fits 2
  have keep (i : Nat) (lo : base v ≤ i) (hi : i < v 2) : z i = a i := if_neg (by omega)
  have frame : Context domain v t pc rowPtr z :=
    active.keep held (fun i lo hi => keep i (by omega) hi)
  have count : readLE z 8 (base v+1248) = xs.length :=
    (read_same 8 (base v+1248) (fun i lo hi => keep i (by omega) (by omega))).trans src.returned.size
  let r := put (put t 10 xs.length) 10 (rv.right xs.length 5)
  have next : Link.AtPC text domain cpu 3 (start+528) r z := by
    apply image.segment (by decide) ready mem
    rw [code.depth,frame.sp,
      show rv.plus (base v) 1248 = base v+1248 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => frame.stack.mapped k (by omega) (by omega))
      count (Link.Reaches.tail _ _ _ _)
  have saved : Preserved t r :=
    (Preserved.put_reg t 10 xs.length rfl).trans (.put_reg _ 10 (rv.right xs.length 5) rfl)
  have depth : r 10 = xs.length / 32 := Nat.shiftRight_eq_div_pow xs.length 5
  refine .done (code.complete image next (frame.after saved) src.rowRoom src.high depth src.limit ?_)
  intro i away
  unfold z Link.moveBytes
  split
  · exact same _ (by unfold scratch; omega)
  exact same _ away

theorem Code.move (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel
      (if xs.length = 0 then start+527 else start+378) w a)
    (live : Context domain v w pc rowPtr a)
    (src : Copy domain v pool arena rowPtr offset data a xs) (size : w 12 = xs.length)
    (same : ∀ i, scratch v i → a i = receipt v m (bodyCost work (VM.units xs.length)) i)
    (separate : data+xs.length ≤ base v+1240 ∨ base v+1256 ≤ data) :
    Link.ThroughMemory text domain
      (Done text domain v pc start m work rowPtr (arena+offset) data (some xs)) s := by
  by_cases empty : xs.length = 0
  · rw [if_pos empty] at hit
    have next := hit.then_tail image (by decide) (code.empty _)
    have depth : put w 10 0 10 = xs.length / 32 := by rw [empty]; rfl
    refine .done (code.complete image next (live.after (.put_reg w 10 0 rfl))
      src.rowRoom src.high depth src.limit ?_)
    intro i away
    unfold Link.moveBytes
    rw [if_neg (by omega)]
    exact same i away
  rw [if_neg empty] at hit
  exact code.copyRun image hit live src size same separate

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.LoadPath
