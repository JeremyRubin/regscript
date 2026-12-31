import ExecBankAgeRegisterRead
import ExecBankAgeRegisterBytes
import ExecBankAgeRelative

/-! All register values are length-checked before the actual byte
  loads. A failure may only leave the temporary span on the stack. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel p len id op pool reg workspace width : Nat}
  {tag : UInt8} {xs : Bytes}

private theorem RegisterCode.decode (shadow : Bool) (code : RegisterCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (write : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+spanStart shadow) w m)
    (data : Live domain v w pc m id op pool) (src : w (ptrReg shadow) = p) (len : w 12 = xs.length)
    (value : SourceOp.Borrow domain m p xs) (away : p+xs.length ≤ base v ∨ v 2 ≤ p) :
    let a := BankOp.span v m p xs.length
    Result text domain s v pc start id op pool a
      (if xs.length = 8 then some (VM.unsigned xs.reverse) else none) := by
  intro a
  have := data.stack.top
  have := data.stack.fits 2
  have := value.room
  let t := put w 14 1
  have desc : Link.AtPC text domain s (fuel+spanSteps shadow) (start+478) t a := by
    apply hit.then_segment image (by cases shadow <;> decide)
    rw [code.span,data.sp,src,len,
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (.tail _ _ _ _))
  have ok := code.ok t
  rw [if_neg (show t 14 ≠ 0 by change 1 ≠ 0; decide)] at ok
  have next := desc.then_tail image (by decide) ok
  let u := put t 14 8
  have live : Live domain v u pc a id op pool :=
    ((data.put 14 1 (by decide)).put 14 8 (by decide)).keep (fun i lo _ => BankOp.span.keep (by omega))
  have step : Link.AtPC text domain s (fuel+spanSteps shadow+1+2)
      (if xs.length ≠ 8 then start+71 else start+481) u a := by
    apply next.then_segment image (by decide)
    rw [code.size]
    change Link.Reaches _ (if u 12 ≠ 8 then _ else _) _ _
    rw [show u 12 = xs.length from len]
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rename_i valid
    rw [if_neg (fun ne => ne valid)] at step
    have ptr : readLE a 8 (base v+8) = p :=
      (BankOp.span.fields (v := v) (m := m) (p := p) (len := xs.length) (by omega) (by omega)).1
    exact code.gatherBytes write image step live ptr
      (value.keep (fun i lo hi => BankOp.span.keep (by omega))) valid
  rename_i invalid
  rw [if_pos invalid] at step
  exact live.toFrame.abort layout image step

theorem RegisterCode.run (code : RegisterCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (write : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+417) w m)
    (data : Live domain v w pc m id op pool) (operand : w 9 = tag.toNat)
    (index : w 14 = tag.toNat-192) (range : 192 ≤ tag.toNat ∧ tag.toNat < 207)
    (source : RegisterSource domain v m pool (tag.toNat-192) xs) :
    ∃ z, (∀ i, i < base v ∨ v 2 ≤ i → z i = m i) ∧
      Result text domain s v pc start id op pool z
        (if xs.length = 8 then some (VM.unsigned xs.reverse) else none) := by
  obtain ⟨_,live,sel,next⟩ := code.choose image hit data operand index range source
  obtain ⟨ws,width,arena,slot,value,away⟩ := source.live
  have := data.stack.top
  unfold Slot at slot
  unfold selected at value away
  by_cases flag : dirty m pool (tag.toNat-192)
  · rw [if_pos flag] at slot value away next
    obtain ⟨_,active,src,n,step⟩ := code.readShadow image next live sel (by omega) slot
    exact ⟨_,fun _ h => BankOp.span.keep (by omega),
      code.decode true layout write image step active src n value away⟩
  rw [if_neg flag] at slot value away next
  obtain ⟨_,active,src,n,step⟩ := code.readValue image next live sel (by omega) arena slot.1 slot.2
  exact ⟨_,fun _ h => BankOp.span.keep (by omega),
    code.decode false layout write image step active src n value away⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
