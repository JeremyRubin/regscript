import RegScript.Nano.Site.Located
import RegScript.Nano.Transaction.ExplicitValue

namespace RegScript.NanoBase.WalkTransaction
open OperandFrame ControlBranch CandidateProbe VM ReleaseMachine

def savedRow := WalkFields.row 4 fun b j =>
  if h : 8*(3-b)+j<32 then (.pin ⟨8*(3-b)+j,h⟩ : Source 32) else .literal false

theorem saved_bits (value : Nat) :
    (fun i => (savedRow i).read (WalkSite.siteBits value))=BankProgram.encodeValue 520 (bigEndian value 4) := by
  funext i
  by_cases marker : i.val=0
  · simp [savedRow,WalkFields.row,BankProgram.encodeValue,marker,Source.read]
  by_cases head : i.val≤10
  · simp [savedRow,WalkFields.row,BankProgram.encodeValue,marker,head,Source.read]
  let byte := (i.val-11)/8
  let bit := (i.val-11)%8
  have bitOK : bit<8 := Nat.mod_lt _ (by decide)
  simp only [savedRow,WalkFields.row,BankProgram.encodeValue,marker,head,if_false]
  by_cases active : byte<4
  · have fits : 8*(3-byte)+bit<32 := by omega
    have ix : byte<(bigEndian value 4).length := by simpa using active
    change (if byte<4 then (if h : 8*(3-byte)+bit<32 then Source.pin ⟨_,h⟩ else .literal false) else .literal false).read _=
      ((bigEndian value 4)[byte]?.getD 0).toNat.testBit bit
    rw [if_pos active,dif_pos fits,List.getElem?_eq_getElem ix,Option.getD_some,bigEndian_byte value 4 byte active]
    change value.testBit (8*(3-byte)+bit)=(BitVec.ofNat 8 (value >>> (8*(3-byte)))).getLsbD bit
    rw [BitVec.getLsbD_ofNat,Nat.testBit_shiftRight];simp [bitOK,Nat.add_comm]
  · change (if byte<4 then _ else Source.literal false).read _=((bigEndian value 4)[byte]?.getD 0).toNat.testBit bit
    rw [if_neg active,List.getElem?_eq_none (by simpa using Nat.le_of_not_gt active)];simp [Source.read]

def storeSite (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (dst : Nat) : Plan m :=
  (Plan.action ((nextSite w).load (valueRow w) savedRow (List.finRange Width))).seq
    (WalkValue.write p.store (valueRow w) (by omega) dst)

/-- Save writes the exact four-byte big-endian coordinate into the
chosen register. The private transfer row and that register are the
only physical pins it can change. -/
theorem storeSite_eq (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (dst : Fin 15)
    (value : Nat) (f : Frame m) (st : State) (holds : StoreHolds (StoreFrame.store bs cs) (p.store.get f) st)
    (original : (nextSite w).get f=WalkSite.siteBits value) (apart : before (valueRow w) p.store) :
    ∃ g t,eval (storeSite p w short dst.val) f=some g ∧ ReleaseMachine.write dst.val (bigEndian value 4) st=some ((),t) ∧
      StoreHolds (StoreFrame.store bs cs) (p.store.get g) t ∧
      ∀ j,(valueRow w).localPin j=none → (p.store.inside ((StoreFrame.store bs cs).register dst)).localPin j=none → g j=f j := by
  let r := valueRow w
  let xs := bigEndian value 4
  let mid := r.put f (BankProgram.encodeValue 520 xs)
  have size : xs.length=4 := by simp [xs]
  have loaded : run ((nextSite w).load r savedRow (List.finRange Width)) f=some mid := by
    rw [Layout.load_all _ _ (before_symm _ _ (row_next w)),original,saved_bits]
  have val : valueOf r mid=xs := by
    simp only [valueOf,mid,Layout.get_put];exact BankProgram.decode_encode _ _ (by omega) (by omega)
  have same : p.store.get mid=p.store.get f := by
    funext i;simp [mid,r,Layout.get,Layout.put,before_symm _ _ apart i]
  obtain ⟨g,t,ran,wrote,next,kept⟩ := WalkValue.write_register p.store r (by omega) dst mid st (same.symm ▸ holds) apart
    (by rw [val];omega)
  rw [val] at wrote
  refine ⟨g,t,?_,wrote,next,?_⟩
  · change (run ((nextSite w).load r savedRow _) f).bind _=_;rw [loaded,Option.bind_some];exact ran
  · intro j row free;rw [kept j free];simp [mid,r,Layout.put,row]

def permittedSite (w : Layout width m) := TimelockCompare.le
  (fun i => if h : i<32 then .pin ((nextSite w).pin ⟨i,h⟩) else .literal false)
  (TimelockCompare.constant 0xfffffffe) 32

theorem permittedSite_eq (w : Layout width m) (f : Frame m) (value : Nat) (fits : value<2^32)
    (data : (nextSite w).get f=WalkSite.siteBits value) :
    run (permittedSite w) f=if value<0xffffffff then some f else none := by
  rw [permittedSite,TimelockCompare.le_eq _ _ _ _ value 0xfffffffe]
  · rw [Nat.mod_eq_of_lt fits,show 0xfffffffe % 2^32 = 0xfffffffe from rfl]
    by_cases room : value<0xffffffff
    · rw [if_pos room,if_pos (by omega)]
    · rw [if_neg room,if_neg (by omega)]
  · intro i lo;rw [dif_pos lo];exact congrFun data ⟨i,lo⟩
  · intro _ _;rfl

end RegScript.NanoBase.WalkTransaction
