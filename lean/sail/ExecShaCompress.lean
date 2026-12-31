import ExecShaFeed
import ExecShaBlock

/-! Compression changes just the eight chaining words and the scratch area of the update frame. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}
  {buf : Bytes}

def Local (sp ctx : Nat) (a m : RAM) :=
  ∀ j, (j < sp+16 ∨ sp+328 ≤ j) → (j < ctx ∨ ctx+32 ≤ j) → a j = m j

theorem Code.compressTable (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+44) w m) (frame : Space domain sp ctx)
    (constants : Constants domain m) (size : buf.length = 64)
    (src : SourceOp.Borrow domain m (ctx+32) buf) (stateIn : Stored m ctx initial)
    (stack : w 2 = sp) (context : w 18 = ctx) (data : w 22 = sp+136) (stop : w 23 = sp+328)
    (readPtr : readLE m 8 sp = ctx+35) (ptr : readLE m 8 (sp+8) = ctx+32)
    (len : w 11 < 2^64) (first : First buf ws) (expanded : Expands ws) :
    ∃ n t a, Kept w t ∧ t 11 = w 11 ∧ t 21 = ctx+32 ∧ t 24 = 64 ∧ Local sp ctx a m ∧
      Stored a ctx (accumulate initial (roundState initial ws 64)) ∧
      Link.AtPC text domain s n (start+27) t a := by
  have := frame.above
  obtain ⟨_, u, a, kept, tab, same, next⟩ := code.makeTable image hit frame size src
    stack data stop readPtr first expanded
  have keep : ∀ j, j < sp+64 ∨ sp+328 ≤ j → a j = m j :=
    fun j h => (same j (by omega)).trans (store_outside _ _ _ _ _ (by omega))
  have ro := constantsKeep constants frame.below (a := a) (fun j h => keep j (by omega))
  have st := stateIn.keep (a := a) (fun j h _ => keep j (by omega))
  obtain ⟨_, v, preserved, b, x, result, mixed⟩ := code.mixAll image next frame ro tab st
    ((kept 2 (by decide)).trans stack) ((kept 18 (by decide)).trans context)
    ((kept 23 (by decide)).trans stop)
  have now := kept.trans preserved
  have ptr' : readLE (spill a sp initial) 8 (sp+8) = ctx+32 :=
    (read_same _ _ (fun j lo hi =>
      (spill.keep _ _ _ (by omega)).trans (keep j (by omega)))).trans ptr
  have count : readLE (spill a sp initial) 8 (sp+64) = w 11 :=
    (read_same _ _ (fun j lo hi =>
      (spill.keep _ _ _ (by omega)).trans (same j (by omega)))).trans (read_store _ _ _ _ len)
  obtain ⟨n, t, saved, count', ptr'', full, exit⟩ := code.feedForward image mixed frame
    (spill.get _ _ _) ((now 2 (by decide)).trans stack)
    ((now 18 (by decide)).trans context) b x ptr' count
  rw [result] at exit
  refine ⟨n,t,_,now.trans saved,count',ptr'',full,?_,writeState.get _ _ _,exit⟩
  intro j free away
  exact (writeState.keep _ _ _ away).trans
    ((spill.keep _ _ _ (by omega)).trans (keep j (by omega)))

theorem Code.compress (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+44) w m) (frame : Space domain sp ctx)
    (constants : Constants domain m) (size : buf.length = 64)
    (src : SourceOp.Borrow domain m (ctx+32) buf) (stateIn : Stored m ctx initial)
    (stack : w 2 = sp) (context : w 18 = ctx) (data : w 22 = sp+136) (stop : w 23 = sp+328)
    (readPtr : readLE m 8 sp = ctx+35) (ptr : readLE m 8 (sp+8) = ctx+32)
    (len : w 11 < 2^64) :
    ∃ n t a, Kept w t ∧ t 11 = w 11 ∧ t 21 = ctx+32 ∧ t 24 = 64 ∧ Local sp ctx a m ∧
      Stored a ctx (Extensions.StreamingSha.step initial (Extensions.StreamingSha.block buf 0)) ∧
      Link.AtPC text domain s n (start+27) t a := by
  rw [step_eq]
  exact code.compressTable image hit frame constants size src stateIn stack context data stop
    readPtr ptr len (first_schedule buf) (schedule_next _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
