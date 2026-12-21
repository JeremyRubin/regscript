import RegScript.Nano.Signature.Stream

namespace RegScript.NanoBase.SignatureStream
open SignatureTemplate TransactionFields

private theorem cat_eq (xs : List (Preimage.Plan α)) : hashes (cat xs)=(xs.map hashes).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (hashes a+·) ih

private theorem plain (xs : List α) (get : α → Preimage.Plan β) (zero : ∀ i,hashes (get i)=0) :
    hashes (group (xs.map get))=1 := by
  change hashes (cat _)+1=1
  rw [cat_eq,List.map_map]
  have all (i : α) : (hashes ∘ get) i=0 := zero i
  simp only [funext all]; induction xs <;> simp_all

set_option linter.unusedSimpArgs false in
/-- Even before excluding mutually incompatible flags, four shared
input hashes, both output modes and one annex fit the seven slots. -/
theorem make_fits (s : Shape) (i : Fin s.inputs.length) (ann : Option Nat) (t : UInt8)
    (v : Form s) (made : make s i ann t=some v) : hashes v≤7 := by
  have prev (j : Fin s.inputs.length) : hashes (prevout j)=0 := rfl
  have amount (j : Fin s.inputs.length) : hashes (raw (.spentAmount j))=0 := rfl
  have seq (j : Fin s.inputs.length) : hashes (raw (.sequence j))=0 := rfl
  have script (j : Fin s.inputs.length) : hashes (varBytes (.spentScript j))=0 := rfl
  have out (j : Fin s.outputs.length) : hashes (output j)=0 := rfl
  have P := plain (List.finRange s.inputs.length) _ prev
  have A := plain (List.finRange s.inputs.length) _ amount
  have Q := plain (List.finRange s.inputs.length) _ seq
  have S := plain (List.finRange s.inputs.length) _ script
  have O := plain (List.finRange s.outputs.length) _ out
  unfold make at made
  cases ok : Auth.sigMode t with
  | none => simp [ok] at made
  | some mode =>
    obtain ⟨any,all,single⟩ := mode
    cases any <;> cases all <;> cases single <;> cases ann <;> by_cases has : i.val<s.outputs.length <;>
      simp [ok,has] at made <;> subst v <;>
      simp only [cat_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,P,A,S,Q,O]
    all_goals simp [cat_eq,hashes,raw,spent,varBytes,prevout,output]

end RegScript.NanoBase.SignatureStream
