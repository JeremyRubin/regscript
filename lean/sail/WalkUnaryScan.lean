import WalkUnarySource
import WalkUnaryPhysical
import WalkConstantScan

/-! The family d structural pass consumes the selector once. SIGHASH
uses the span reader, SPECSTR branches on its ID, TXGET can read an
index, and unary numeric and byte operations can read a source. -/
namespace RegScript.RV64.SailProof.WalkBatch.Unary

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text bytes : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers}
  {pc p len start byte take compact addr ext extTake : Nat} {m : RAM} {b kind : UInt8} {bs : List UInt8}

private theorem directScan (code : ScanCode (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes) (exit_ : ScanExit text start)
    (ready : Consumed text domain s v pc start b kind p len bs m)
    (h : Caller domain v pc p len) (scan : v 11 = 1) (upper : 79 < kind.toNat) :
    OperandStep text domain s v pc p len m (Wire.fixed (size kind) (kind::bs)) := by
  obtain ⟨_,w,frame,same,input,mode,_,_,field,rd,_,_,hit⟩ := ready
  rw [offset,if_pos (by omega),if_pos upper] at hit
  have test := code.extended rv w
  dsimp only at test
  rw [field,show put w 15 (rv.plus 0 15) 15 = 15 from rfl] at test
  let t := put w 15 (rv.plus 0 15)
  have live := frame.write 15 (rv.plus 0 15) (by decide)
  by_cases escape : lo kind = 15
  · rw [if_neg (fun ne => ne escape)] at test
    rw [size,if_pos ⟨upper,escape⟩]
    exact Extended.prepend kind (code.source leaf exit_ (hit.then_tail leaf.toImage (by decide) test)
      live h input same rd (mode.trans scan))
  rw [if_pos escape] at test
  rw [size,if_neg (fun ok => escape ok.2)]
  have skip := code.direct t
  rw [if_pos (show t 8 ≠ 0 by rw [show t 8 = v 11 from mode,scan]; decide)] at skip
  have done := ((hit.then_tail leaf.toImage (by decide) test).then_tail
    leaf.toImage (by decide) skip).then_tail leaf.toImage (by decide) (code.complete rv t)
  exact ⟨_,same,exit_.packed done (live.write 10 _ (by decide)),input⟩

private theorem select (code : ScanCode (loadLinked text 0) start byte)
    (r : Extended.Reader text start ext byte extTake) (constants : Constant.Reader text start compact take)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (entry : AtHandler text domain s start pc v (fetched v p len b bs) m (handler b))
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m bs)
    (room : (b::bs).length ≤ len) (scan : v 11 = 1) (family : b.toNat / 16 = 13) :
    OperandStep text domain s v pc p len m
      (ReleaseRange.physical Extensions.reader dir current depth b bs) := by
  have image := r.exit_.image
  cases bs with
  | nil =>
    rw [empty dir current depth family]
    rw [route family] at entry
    obtain ⟨_,w,keep,frame,hit⟩ := entry
    have f := fields family keep h
    have test := code.more w
    rw [if_neg (fun ne => ne (by rw [f.next,f.end_]; simp at room ⊢; omega))] at test
    have done := (hit.then_tail image (by decide) test).then_tail image (by decide)
      (code.missing rv w)
    exact ⟨_,fun _ _ _ => rfl, r.exit_.finish done (frame.write 10 _ (by decide))⟩
  | cons tag tail =>
    have peek := code.peek image family entry h input room
    by_cases packed : 47 < tag.toNat
    · have consumed := code.consume image peek h input room packed
      by_cases tx : hi tag = 4
      · exact r.txScan code.toCode dir current depth family tx consumed h (by omega)
      rw [physical dir current depth family tx]
      by_cases spec : tag.toNat ≤ 63
      · rw [if_pos ⟨packed,spec⟩]
        exact constants.spec h (by omega) consumed packed spec
      rw [if_neg (by omega)]
      have above : 79 < tag.toNat := by
        rw [hi, show rv.right tag.toNat 4 = tag.toNat / 16 from Nat.shiftRight_eq_div_pow _ 4] at tx
        omega
      exact directScan code r.byte_ r.exit_ consumed h scan above
    have other : hi tag ≠ 4 := by
      rw [hi, show rv.right tag.toNat 4 = tag.toNat / 16 from Nat.shiftRight_eq_div_pow _ 4]
      omega
    rw [physical dir current depth family other, if_neg (by omega), size, if_neg (by omega)]
    exact code.flagsScan constants.tail peek h input scan (by omega)

theorem scan (code : ScanCode (loadLinked text 0) start byte)
    (r : Extended.Reader text start ext byte extTake) (constants : Constant.Reader text start compact take)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (mode : v 11 = 1)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 13) :
    OperandStep text domain s v pc p len m
      (ReleaseRange.physical Extensions.reader dir current depth b bs) := by
  have pending : Pending b := by unfold Pending; rw [route family]; decide
  have hit := headers.scan entry ram h input (by omega) pending ⟨rom.toRodata,rom.protectedTable⟩
  obtain ⟨a,same,result⟩ := select code r constants dir current depth hit h
    (h.afterHeader input) input.remaining mode family
  exact ⟨a,same.trans h.consumedOutside,result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Unary
