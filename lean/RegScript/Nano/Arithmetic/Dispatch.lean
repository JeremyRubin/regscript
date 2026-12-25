import RegScript.Nano.Meter.MeteredPacked

namespace RegScript.NanoBase.ArithmeticCall
open ReleaseMachine OperandFrame

private def checked (bs cs : Nat) (short : 8≤bs) (st : State) (a : Args) (ord : Option Nat) (tail : Bytes)
    (_fit : StoreFrame.fits bs cs st) (_bound : st.remaining<2^32) :=
  MeteredCall.execute bs cs short false st a ord tail

private def checkedPacked (bs cs : Nat) (short : 8≤bs) (st : State) (a : Args) (ord : Option Nat) (tail : Bytes)
    (_fit : StoreFrame.fits bs cs st) (_bound : st.remaining<2^32) :=
  MeteredCall.packed bs cs short false st a ord tail

@[csimp] private theorem checked_packed : checked = checkedPacked := by
  funext bs cs short st a ord tail fit bound
  exact (MeteredCall.packed_eq bs cs short false st a ord tail fit bound).symm

private def reference (ord : Option Nat) (op : UInt8) (dst upper : Nat) : Op Unit := fun st =>
  (debit (decide (op=32)).toNat st).bind (fun q => Opcode.stage (effects ord) op dst upper q.2)

private theorem reference_eq (ord : Option Nat) (op : UInt8) (dst upper : Nat) :
    reference ord op dst upper = (do debit (decide (op=32)).toNat; Opcode.stage (effects ord) op dst upper) := by
  funext st
  unfold reference
  cases h : debit (decide (op=32)).toNat st with
  | none => simp [bind,StateT.bind,h]
  | some v => rcases v with ⟨_,t⟩; simp [bind,StateT.bind,h]

/-- A valid public window has byte destinations, bounded ordinals and a
32-bit budget. The total handler also covers arbitrary model states. -/
def stage (ord : Option Nat) (op : UInt8) (dst upper : Nat) : Op Unit := fun st =>
  match st.code with
  | sx::sy::tail =>
    let bs := StoreFrame.bankCount st
    let cs := StoreFrame.cellCount st
    if ok : StoreFrame.fits bs cs st ∧ st.remaining<2^32 ∧ ord.getD 0<2^64 ∧ dst<256 ∧ upper<256 then
      checked bs cs (Nat.le_max_left ..) st ⟨op,sx,sy,dst.toUInt8,upper.toUInt8⟩ ord tail ok.1 ok.2.1
    else reference ord op dst upper st
  | _ => reference ord op dst upper st

private theorem stage_eq (ord : Option Nat) (op : UInt8) (dst upper : Nat) :
    stage ord op dst upper = reference ord op dst upper := by
  funext st
  unfold stage
  split
  · rename_i sx sy tail code
    dsimp only
    split
    · rename_i fit
      obtain ⟨fit,budget,small,lo,hi⟩ := fit
      have bound (o : Nat) (inOrd : o ∈ ord) : o<2^64 := by cases ord <;> simp_all
      have h := MeteredCall.stage_eq (StoreFrame.bankCount st) (StoreFrame.cellCount st) (Nat.le_max_left ..)
        st ⟨op,sx,sy,dst.toUInt8,upper.toUInt8⟩ ord tail fit budget bound code
      simpa only [checked,reference,Nat.toUInt8,UInt8.toNat_ofNat_of_lt' lo,UInt8.toNat_ofNat_of_lt' hi] using h
    · rfl
  · rfl

def arithmetic (ord : Option Nat) (op : UInt8) (dst : Nat) : Op Unit :=
  if Opcode.arithmeticKind op.toNat then stage ord op dst 0 else failure

theorem arithmetic_eq (ord : Option Nat) :
    arithmetic ord = ReleaseWords.arithmetic (effects ord) := by
  funext op dst
  unfold arithmetic
  split
  · rename_i live
    have no : op ≠ 32 := by rintro rfl; contradiction
    rw [stage_eq,reference_eq,Opcode.arithmetic_eq _ _ _ live]
    simp only [no,decide_false,Bool.toNat_false]
    funext st
    simp [bind,StateT.bind,debit]
  · rename_i other
    rw [Opcode.arithmeticKind_iff] at other
    funext st
    simp only [ReleaseWords.arithmetic,bind,StateT.bind]
    apply Eq.symm
    apply Option.bind_eq_none_iff.mpr
    intro x _
    apply Option.bind_eq_none_iff.mpr
    intro y _
    split <;> first | rfl | simp_all

end RegScript.NanoBase.ArithmeticCall
