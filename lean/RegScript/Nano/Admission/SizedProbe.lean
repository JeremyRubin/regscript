import RegScript.Nano.Admission.SizedLeaf
import RegScript.Nano.Admission.CandidatePorts

namespace RegScript.NanoBase.SizedProbe
open Std.Tactic.BVDecide ShaMessage CompiledMerkle CandidateProbe

private def inputs (s : CandidatePorts.Shape) :=
  CandidatePorts.length s ++ CandidatePorts.expanded s ++ CandidatePorts.path s ++ CandidatePorts.script s

private def live (n : Nat) : BVExpr 32 := .extract 0 32 (.var 0 : BVExpr (8*n))

private theorem live_eq (s : CandidatePorts.Shape) (f : Frame (CandidatePorts.args s))
    (fit : Auth.DecodedFrame.length s.item ((CandidatePorts.decoder s).get f) ≤ Auth.DecodedFrame.maximum) :
    ((live (inputs s).length).eval (assign (inputs s) f)).toNat =
      Auth.DecodedFrame.length s.item ((CandidatePorts.decoder s).get f) := by
  let amount := Auth.DecodedFrame.length s.item ((CandidatePorts.decoder s).get f)
  have result : (live (inputs s).length).eval (assign (inputs s) f) = BitVec.ofNat 32 amount := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have jb : j/8 < 4 := by omega
    have ip : j/8 < (inputs s).length := by simp [inputs]; omega
    let i : Fin (inputs s).length := ⟨j/8,ip⟩
    let bit : Fin 8 := ⟨j%8,by omega⟩
    have pos : 8*i.val+bit.val=j := by dsimp [i,bit]; omega
    have value := assign_bit (inputs s) f i bit
    rw [pos] at value
    have which : (inputs s)[i.val] = (CandidatePorts.length s)[j/8]'(by simp [jb]) := by
      simp [inputs,i,jb]
    rw [which] at value
    have byIndex (u : Fin 4) (h : u.val < (CandidatePorts.length s).length) :
        (CandidatePorts.length s)[u.val] = fun v => (CandidatePorts.decoder s).pin (Auth.DecodedFrame.lengthPin s.item ⟨8*u.val+v.val,by have := u.isLt; have := v.isLt; omega⟩) := by
      unfold CandidatePorts.length; exact List.getElem_ofFn _
    rw [byIndex ⟨j/8,jb⟩] at value
    simp only [live,BVExpr.eval_extract,BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and,Nat.zero_add,
      BitVec.getLsbD_ofNat,value]
    have same : (⟨8*(j/8)+bit.val,by dsimp [bit]; omega⟩ : Fin 64) = ⟨j,by omega⟩ := Fin.ext pos
    rw [same]; exact CandidatePorts.length_bit s f _
  have low : amount < 2^32 := Nat.lt_of_le_of_lt fit (by decide)
  rw [result, BitVec.toNat_ofNat, Nat.mod_eq_of_lt low]

private def record (n m k : Nat) :=
  let total := 4+n+m+k
  let l := SizedLeaf.hash (fixed total 4 n) (live total)
  let p := fixed total (4+n) m
  let s := fixed total (4+n+m) k
  let good := equal s (literal 0x52 :: literal 0x20 :: root p l)
  mux good (literal 1) (literal 0) :: l

def expr (s : CandidatePorts.Shape) : BVExpr 264 :=
  .extract 0 264 (ByteOutput.pack (record (CandidatePorts.capacity s) s.siblings s.script))

def body (s : CandidatePorts.Shape) (src : Layout (CandidatePorts.args s) frame)
    (scratch : Layout (Circuit.wordProgram (expr s)).size frame) (out : Layout 264 frame) : Body frame :=
  call (expr s) (inputs s) src scratch out

private theorem expr_eq (s : CandidatePorts.Shape) (f : Frame (CandidatePorts.args s))
    (fits : Auth.DecodedFrame.length s.item ((CandidatePorts.decoder s).get f) ≤ CandidatePorts.capacity s) :
    ByteOutput.read 33 ((expr s).eval (assign (inputs s) f)) =
      result (Auth.DecodedFrame.output s.item ((CandidatePorts.decoder s).get f))
        ((CandidatePorts.path s).map (octet f)) ((CandidatePorts.script s).map (octet f)) := by
  let a := assign (inputs s) f
  let n := CandidatePorts.capacity s
  let total := 4+n+s.siblings+s.script
  have size : (inputs s).length = total := by simp [inputs,total,n,Nat.add_assoc]
  have decSize : ((live total).eval a).toNat = Auth.DecodedFrame.length s.item ((CandidatePorts.decoder s).get f) := by
    rw [←size]; exact live_eq s f (Nat.le_trans fits (Nat.min_le_left ..))
  have src (j k : Nat) (h : j+k ≤ total) :
      (fixed total j k).map (byte a) = (((inputs s).drop j).take k).map (octet f) := by
    rw [←size,fixed_eq]; omega
  have prog := src 4 n (by dsimp [total]; omega)
  have path := src (4+n) s.siblings (by dsimp [total]; omega)
  have spent := src (4+n+s.siblings) s.script (by omega)
  have e1 : (inputs s).drop 4 = CandidatePorts.expanded s ++ CandidatePorts.path s ++ CandidatePorts.script s := by
    simp [inputs,List.append_assoc]
  have e2 : (inputs s).drop (4+n) = CandidatePorts.path s ++ CandidatePorts.script s := by
    rw [←List.drop_drop,e1]; simp [n,List.append_assoc]
  have e3 : (inputs s).drop (4+n+s.siblings) = CandidatePorts.script s := by rw [←List.drop_drop,e2]; simp
  rw [e1,show List.take n (CandidatePorts.expanded s ++ CandidatePorts.path s ++ CandidatePorts.script s) =
    CandidatePorts.expanded s by simp [n,List.append_assoc]] at prog
  rw [e2,show List.take s.siblings (CandidatePorts.path s ++ CandidatePorts.script s) = CandidatePorts.path s by simp] at path
  rw [e3,show List.take s.script (CandidatePorts.script s) = CandidatePorts.script s by exact List.take_of_length_le (by simp)] at spent
  have leafVal := SizedLeaf.hash_eq (fixed total 4 n) (live total) a (by simpa [fixed,decSize] using fits)
    (by rw [decSize]; exact Nat.le_trans fits (Nat.min_le_left ..))
  rw [prog,decSize,CandidatePorts.expanded_prefix s f _ rfl fits] at leafVal
  change ByteOutput.read 33 ((BVExpr.extract 0 (8*33) (ByteOutput.pack (record n s.siblings s.script))).eval a) = _
  rw [packed _ _ _ (by simp [record,SizedLeaf.hash_length])]
  dsimp only [total] at leafVal path spent
  simp only [record,List.map_cons,mux_eq,equal_eq,root_eq,leafVal,path,spent]
  rfl

theorem body_eq (s : CandidatePorts.Shape) (src : Layout (CandidatePorts.args s) frame)
    (scratch : Layout (Circuit.wordProgram (expr s)).size frame) (out : Layout 264 frame) (f : Frame frame)
    (apart : ∀ i, scratch.localPin (src.pin i) = none) (separate : ∀ i, out.localPin (scratch.pin i) = none)
    (fits : Auth.DecodedFrame.length s.item ((CandidatePorts.decoder s).get (src.get f)) ≤ CandidatePorts.capacity s) :
    ∃ g, run (body s src scratch out) f = some g ∧ observe out g =
      result (Auth.DecodedFrame.output s.item ((CandidatePorts.decoder s).get (src.get f)))
        ((CandidatePorts.path s).map (octet (src.get f))) ((CandidatePorts.script s).map (octet (src.get f))) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  obtain ⟨g,ran,val,other⟩ := call_eq (expr s) (inputs s) src scratch out f apart separate
  exact ⟨g,ran,val.trans (expr_eq s _ fits),other⟩

end RegScript.NanoBase.SizedProbe
