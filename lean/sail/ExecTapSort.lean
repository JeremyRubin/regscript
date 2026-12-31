import ExecTapPair

/-! The first iteration keeps the sibling in s2 and its width in s3. Later iterations use s3 and s11. The two paths materialize the same ordered descriptor table. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}

structure PairCall (domain : Nat → Prop) (sp : Nat) (m : RAM) (w : Registers)
    (start p q : Nat) (xs ys : Bytes) (first : Bool) : Prop where
  left : Span domain sp m p xs
  right : Span domain sp m q ys
  ptr : w 2 = sp
  table : w 24 = sp+16
  sibling : w (if first then 18 else 19) = q
  len : w (if first then 19 else 27) = 32
  link : w 1 = address (if first then start+88 else start+143)
  a : w 10 = p
  b : w 11 = q
  size : w 12 = 32
  node : readLE m 8 (sp+152) = p
  width : readLE m 8 (sp+160) = 32

def pairPC (start : Nat) (first : Bool) := if first then start+104 else start+157

def choosePC (start : Nat) (first reverse : Bool) :=
  if first then (if reverse then start+98 else start+89)
  else (if reverse then start+151 else start+144)

def fields (t : Registers) (p : Nat) := put (put t 10 p) 11 32

theorem Code.descriptors (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text) (space : Space domain sp)
    (call : PairCall domain sp m w start p q xs ys first)
    (regs : Restores w t)
    {reverse : Bool}
    (hit : Link.AtPC text domain s fuel (choosePC start first reverse) t m) :
    Link.AtPC text domain s (fuel+(if reverse then 6 else 7)) (pairPC start first)
      (fields t p) (Tap.pair m sp p q reverse) := by
  have ptr := (regs 2 (by decide) rfl).trans call.ptr
  have table := (regs 24 (by decide) rfl).trans call.table
  have src := call.sibling
  have len := call.len
  have zero : rv.plus (sp+16) 0 = sp+16 := Nat.mod_eq_of_lt (by have := space.fits; omega)
  have eight : rv.plus (sp+16) 8 = sp+24 := Nat.mod_eq_of_lt (by have := space.fits; omega)
  cases first <;> cases reverse
  all_goals
    simp only [choosePC,pairPC,Bool.false_eq_true,↓reduceIte] at src len hit ⊢
    apply hit.then_segment image (by decide)
    first | rw [code.firstLeft] | rw [code.firstRight] | rw [code.left] | rw [code.right]
    simp (disch := decide) only [ptr,table,regs 18 (by decide) rfl,regs 19 (by decide) rfl,
      regs 27 (by decide) rfl,src,len,space.addr,zero,eight]
    refine Link.Reaches.load (space.slot (by decide)) call.node ?_
    refine Link.Reaches.load (space.slot (by decide)) call.width ?_
    iterate 4 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _

theorem Code.sort (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text) (space : Space domain sp)
    (hit : Link.AtPC text domain s fuel 49155 w m)
    (call : PairCall domain sp m w start p q xs ys first)
    (resume : ∀ back f t a, Link.AtPC text domain back f (pairPC start first) t a →
      Restores w t → Parts domain sp a xs ys → (∀ j, j < sp ∨ sp+32 ≤ j → a j = m j) →
      Link.ThroughMemory text domain post back) : Link.ThroughMemory text domain post s := by
  have left : SourceOp.Borrow domain m (w 10) xs := by rw [call.a]; exact call.left.source
  have right : SourceOp.Borrow domain m (w 11) ys := by rw [call.b]; exact call.right.source
  have hl := call.size.trans call.left.size.symm
  have hr := call.size.trans call.right.size.symm
  have abi : Link.CompareCall domain w (if first then start+88 else start+143) :=
    ⟨call.link,by rw [call.size]; decide,by rw [hl]; exact Nat.le_of_lt left.room,
      by rw [hl]; exact left.mapped,by rw [hr]; exact Nat.le_of_lt right.room,by rw [hr]; exact right.mapped⟩
  refine .compare hit abi ?_
  intro back t ready cover regs result
  obtain ⟨swap,keep⟩ := sorted left right hl hr result
  let reverse := decide (rv.signedKey 0 < rv.signedKey (t 10))
  have next : Link.AtPC text domain back 1 (choosePC start first reverse) t m := by
    apply image.segment (by decide) ready cover
    cases first <;> simp only [choosePC,reverse,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
    all_goals first | rw [code.order] | rw [code.firstOrder]
    all_goals split <;> exact Link.Reaches.tail _ _ _ _
  refine resume _ _ _ _ (code.descriptors image space call regs next) ?_ ?_ (fun _ => pair.keep)
  · exact fun i ne h => ((Preserved.put_reg t 10 p rfl).trans (.put_reg _ 11 32 rfl) i h).trans
      (regs i ne h)
  by_cases branch : rv.signedKey 0 < rv.signedKey (t 10)
  · rw [show reverse = true from decide_eq_true branch]
    exact pair.right call.left call.right (swap branch)
  rw [show reverse = false from decide_eq_false branch]
  exact pair.left call.left call.right (keep branch)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
