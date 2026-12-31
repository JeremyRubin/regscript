import RegScript.Nano.Values.FieldWorkspace
import RegScript.Nano.Values.FieldRows
import RegScript.Nano.Values.FieldCharge

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkReduction
open CandidateProbe OperandFrame PresentedExecution ControlBranch MountedTrace

private abbrev cs := RawSpend.cells

theorem fieldReductionSeparate (s : PresentedFrame.Shape) (extra : Nat) :
    before (fieldArea s cs extra) (reductionArea s cs extra) :=
  embedding_before _ _ _ (by intro j;simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt j.isLt])

private theorem output_eq (n : Nat) (f : Frame 32) (size : n≤520) :
    (fun k => (WalkFields.row n outputBit k).read f)=BankProgram.encodeValue 520 (VM.bigEndian (bits f).toNat n).reverse := by
  have len : (VM.bigEndian (bits f).toNat n).reverse.length=n := by simp
  rw [←len] at size
  have enc := WalkFields.row_eq (VM.bigEndian (bits f).toNat n).reverse size outputBit f
  apply Eq.trans _ (enc ?_)
  · rw [len]
  intro i h j hj
  simp only [VM.bigEndian,List.map_reverse,List.reverse_reverse,List.getElem_map,List.getElem_range]
  change _ = (BitVec.ofNat 8 ((bits f).toNat >>> (8*i))).getLsbD j
  rw [BitVec.getLsbD_ofNat,Nat.testBit_shiftRight,decide_eq_true hj,Bool.true_and]
  let k := 8*i+j
  by_cases used : k<32
  · simp only [outputBit,show 8*i+j=k from rfl,dif_pos used,Source.read]
    exact (bits_at f ⟨k,used⟩).symm
  · simp only [outputBit,show 8*i+j=k from rfl,dif_neg used,Source.read]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bits f).isLt (Nat.pow_le_pow_right (by decide) (by omega : 32≤k)))).symm

private theorem highWord (w : Layout width m) (f : Frame m) (n : Nat) :
    TapeInvocation.readWord f (highPins w n) = (bits ((sum w).get f)).toNat / 256^n := by
  have eq : bits (fun j => f (highPins w n j)) =
      (bits ((sum w).get f)).extractLsb' (8*n) (32-8*n) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb',show decide (i<32-8*n)=true from decide_eq_true hi,Bool.true_and,
      bits_at _ (⟨i,hi⟩ : Fin (32-8*n)),bits_at _ (⟨8*n+i,by omega⟩ : Fin 32)];rfl
  unfold TapeInvocation.readWord
  rw [eq,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  change (_ / 256^n) % 2^(32-8*n) = _ / 256^n
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
  change _ < 2^(32-8*n)*(2^8)^n
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.lt_of_lt_of_le (bits ((sum w).get f)).isLt (Nat.pow_le_pow_right (by decide) (by omega))

theorem finish_eq (i : Input s extra) (regions : BorrowedRegions i) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (dst n total : Nat) (positive : 1≤n) (short : n≤8) (acc : (bits ((sum (reductionArea s cs extra)).get f)).toNat=total) :
    Option.Rel (holds i refs os)
      (eval (finish (MountedSeed.store s extra) (PresentedExecution.ports s cs extra).scratch (reductionArea s cs extra) (by decide) dst n) f)
      (((CSource.ReleaseFieldOps.fixed total n).map List.reverse).bind (fun v => (ReleaseMachine.write dst v st).map Prod.snd)) := by
  let w := reductionArea s cs extra
  let r := (PresentedExecution.ports s cs extra).scratch
  have tmp : Temporary s extra r := (fieldTemporary s extra).inside _
  have sep : before r w := fun j => fieldReductionSeparate s extra ((Product.right _ Width).pin j)
  have free : before (sum w) r := before_symm _ _ (outside_embedding _ _ _ (outside_embedding _ _ _ sep))
  let value := (VM.bigEndian total n).reverse
  let map := WalkFields.row n outputBit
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
  rw [finish,CSource.ReleaseFieldOps.fixed]
  change Option.Rel _ (if TapeInvocation.readWord f (highPins w n) ≤ 0 then eval post f else none) _
  rw [highWord,acc]
  have test : total / 256^n ≤ 0 ↔ total < 256^n := by
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.succ_eq_add_one,Nat.zero_add,Nat.one_mul]
  simp only [test,positive,short,true_and]
  split
  · exact write
  · exact .none

end RegScript.NanoBase.WalkReduction
