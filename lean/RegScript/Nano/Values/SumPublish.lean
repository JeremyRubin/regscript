import RegScript.Nano.Values.FieldWorkspace
import RegScript.Nano.Values.SumCircuit
import RegScript.Nano.Values.FieldCharge

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkSum
open CandidateProbe OperandFrame PresentedExecution ControlBranch MountedTrace

private abbrev cs := RawSpend.cells

theorem fieldSumSeparate (s : PresentedFrame.Shape) (extra : Nat) :
    before (fieldArea s cs extra) (sumArea s cs extra) :=
  embedding_before _ _ _ (by intro j;simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt j.isLt])

private def outputBit (n byte pin : Nat) : Source 16 :=
  let bit := 8*(n-1-byte)+pin
  if h : bit<16 then .pin ⟨bit,h⟩ else .literal false

private theorem output_eq (n : Nat) (f : Frame 16) (size : n≤520) :
    (fun k => (WalkFields.row n (outputBit n) k).read f)=BankProgram.encodeValue 520 (VM.bigEndian (bits f).toNat n) := by
  have len : (VM.bigEndian (bits f).toNat n).length=n := by simp
  rw [←len] at size
  have enc := WalkFields.row_eq (VM.bigEndian (bits f).toNat n) size (outputBit n) f
  apply Eq.trans _ (enc ?_)
  · rw [len]
  intro i h j hj
  rw [WalkFields.outputBit _ n i j (by omega) hj]
  let k := 8*(n-1-i)+j
  by_cases used : k<16
  · simp only [outputBit,show 8*(n-1-i)+j=k from rfl,dif_pos used,Source.read]
    exact (bits_at f ⟨k,used⟩).symm
  · simp only [outputBit,show 8*(n-1-i)+j=k from rfl,dif_neg used,Source.read]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bits f).isLt (Nat.pow_le_pow_right (by decide) (by omega : 16≤k)))).symm

private theorem highWord (w : Layout width m) (f : Frame m) :
    TapeInvocation.readWord f (fun i : Fin 8 => (sum w).pin ⟨8+i.val,by have := i.isLt;omega⟩) =
      (bits ((sum w).get f)).toNat/256 := by
  have eq : bits (fun i : Fin 8 => f ((sum w).pin ⟨8+i.val,by have := i.isLt;omega⟩)) =
      (bits ((sum w).get f)).extractLsb' 8 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_extractLsb',show decide (j<8)=true from decide_eq_true hj,Bool.true_and,
      bits_at _ (⟨j,hj⟩ : Fin 8),bits_at _ (⟨8+j,by omega⟩ : Fin 16)];rfl
  change (bits _).toNat=_
  rw [eq]
  change ((bits ((sum w).get f)).toNat >>> 8)%2^8=_
  rw [Nat.shiftRight_eq_div_pow]
  have := (bits ((sum w).get f)).isLt
  omega

theorem finish_eq (i : Input s extra) (regions : BorrowedRegions i) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (dst n total : Nat) (short : n≤8) (acc : (bits ((sum (sumArea s cs extra)).get f)).toNat=total) :
    Option.Rel (holds i refs os)
      (eval (finish (MountedSeed.store s extra) (PresentedExecution.ports s cs extra).scratch (sumArea s cs extra) (by decide) dst n) f)
      ((CSource.ReleaseFieldOps.fixed total n).bind (fun v => (ReleaseMachine.write dst v st).map Prod.snd)) := by
  let w := sumArea s cs extra
  let r := (PresentedExecution.ports s cs extra).scratch
  have tmp : Temporary s extra r := (fieldTemporary s extra).inside _
  have sep : before r w := fun j => fieldSumSeparate s extra ((Product.right _ Width).pin j)
  have free : before (sum w) r := before_symm _ _ (outside_embedding _ _ _ (outside_embedding _ _ _ sep))
  let value := VM.bigEndian total n
  let map := WalkFields.row n (outputBit n)
  let post := (Plan.action ((sum w).load r map (List.finRange Width))).seq (WalkValue.write (MountedSeed.store s extra) r (by decide) dst)
  change (bits ((sum w).get f)).toNat=total at acc
  have encode : (fun k => (map k).read ((sum w).get f))=BankProgram.encodeValue 520 value := by
    simpa only [map,value,acc] using output_eq n ((sum w).get f) (by omega)
  have write : Option.Rel (holds i refs os) (eval post f) ((ReleaseMachine.write dst value st).map Prod.snd) := by
    have load := Layout.load_all (sum w) r free map f
    rw [encode] at load
    simp only [post,eval,load,Option.bind_some]
    let g := r.put f (BankProgram.encodeValue 520 value)
    have held := tmp.holds i regions refs os f g st old (fun j off => by simp only [g,Layout.put,off])
    have fits : value.length≤520 := by simp [value];omega
    apply writeRow i refs os g st r (before_symm _ _ tmp.store) held dst value _ fits regions.store
    rw [valueOf,show r.get g=_ from Layout.get_put ..,BankProgram.decode_encode _ _ fits fits]
  have bound : total<2^16 := acc ▸ (bits ((sum w).get f)).isLt
  rw [finish,CSource.ReleaseFieldOps.fixed]
  by_cases zero : n=0
  · subst n;simp;exact .none
  rw [if_neg zero]
  by_cases single : n=1
  · subst n
    have high := (highWord w f).trans (congrArg (fun a => a/256) acc)
    change Option.Rel _ (eval (.word _ 0 (fun _ => post)) f) _
    change Option.Rel _ (if TapeInvocation.readWord f _≤0 then eval post f else none) _
    rw [high]
    by_cases within : total<256
    · simp only [Nat.pow_one,show total/256≤0 by omega,if_true,within]
      exact write
    · simp [Nat.pow_one,show ¬total/256≤0 by omega,within]
  · rw [if_neg single]
    have room : 256^2≤256^n := Nat.pow_le_pow_right (by decide) (by omega)
    have ok : 1≤n ∧ n≤8 ∧ total<256^n := by omega
    rw [if_pos ok,Option.bind_some]
    exact write

end RegScript.NanoBase.WalkSum
