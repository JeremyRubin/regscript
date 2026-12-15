import RegScript.NanoArithmeticPacked

namespace RegScript.NanoBase.ArithmeticCall
open ReleaseMachine OperandFrame

private theorem inRange (ord : Option Nat) (h : ord.getD 0 < 2^64) :
    ∀ o∈ord, o<2^64 := by cases ord <;> simp_all

private def checked (bs cs : Nat) (short : 8≤bs) (st : State) (a : Args) (ord : Option Nat) (tail : Bytes)
    (_fit : StoreFrame.fits bs cs st) (_range : ord.getD 0 < 2^64) (_code : st.code=a.sx::a.sy::tail) :=
  runWindow bs cs short st a ord tail

private def checkedPacked (bs cs : Nat) (short : 8≤bs) (st : State) (a : Args) (ord : Option Nat) (tail : Bytes)
    (_fit : StoreFrame.fits bs cs st) (_range : ord.getD 0 < 2^64) (_code : st.code=a.sx::a.sy::tail) :=
  packed bs cs short st a ord tail

@[csimp] private theorem checked_packed : checked = checkedPacked := by
  funext bs cs short st a ord tail fit range code
  exact (runWindow_eq _ _ _ _ _ _ _ fit (inRange ord range) code).trans
    (packed_eq _ _ _ _ _ _ _ fit (inRange ord range) code).symm

/-- The public format uses byte destinations and a bounded store.
The mathematical release interpreter also admits arbitrary initial states. -/
def stage (ord : Option Nat) (op : UInt8) (dst upper : Nat) : Op Unit := fun st =>
  match code : st.code with
  | sx::sy::tail =>
    let bs := StoreFrame.bankCount st
    let cs := StoreFrame.cellCount st
    if ok : StoreFrame.fits bs cs st ∧ ord.getD 0 < 2^64 ∧ dst<256 ∧ upper<256 then
      checked bs cs (Nat.le_max_left ..) st ⟨op,sx,sy,dst.toUInt8,upper.toUInt8⟩ ord tail ok.1 ok.2.1 code
    else Opcode.stage (effects ord) op dst upper st
  | _ => Opcode.stage (effects ord) op dst upper st

theorem stage_eq (ord : Option Nat) (op : UInt8) (dst upper : Nat) :
    stage ord op dst upper = Opcode.stage (effects ord) op dst upper := by
  funext st
  unfold stage
  split
  · rename_i sx sy tail code
    dsimp only
    split
    · rename_i fit
      obtain ⟨fit,small,lo,hi⟩ := fit
      have bound (o : Nat) (inOrd : o ∈ ord) : o<2^64 := by cases ord <;> simp_all
      have h := runWindow_eq (StoreFrame.bankCount st) (StoreFrame.cellCount st) (Nat.le_max_left ..)
        st ⟨op,sx,sy,dst.toUInt8,upper.toUInt8⟩ ord tail fit bound code
      simpa only [checked,Nat.toUInt8,UInt8.toNat_ofNat_of_lt' lo,UInt8.toNat_ofNat_of_lt' hi] using h
    · rfl
  · rfl

def arithmetic (ord : Option Nat) (op : UInt8) (dst : Nat) : Op Unit := do
  let high ← if op=0x20 then do
    let h ← codeByte
    guard (h<16)
    debit 1
    pure h.toNat
  else pure 0
  stage ord op dst high

theorem arithmetic_eq (ord : Option Nat) :
    arithmetic ord = ReleaseWords.arithmetic (effects ord) := by
  rw [←Opcode.arithmetic_eq]
  funext op dst
  simp only [arithmetic,Opcode.arithmetic,stage_eq]
  rfl

end RegScript.NanoBase.ArithmeticCall
