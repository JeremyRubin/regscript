import RegScript.Nano.Segments.HashArgs
import RegScript.Nano.Values.EqualSource
import RegScript.CPolicyFrame

namespace RegScript.NanoBase.ScannedOperands
open ReleaseControl

/-- Exactly the ordinary non-policy families produced by the scanner.
The count is read from the indicated position in the committed bytes. -/
inductive Core (h : UInt8) (args : Bytes) : Prop where
  | one (family : h.toNat/16=0 ∨ h.toNat/16=13) (width : args.length=1)
  | literal (family : h.toNat/16=2) (shape : ReleaseConstantFields.Shape args)
  | slice (fields : ReleaseSliceFields.Fields) (family : h.toNat/16=3)
      (size : args.length=3) (decoded : ReleaseSliceFields.decode .short args=some fields)
  | fixed4 (family : h.toNat/16=4 ∨ h.toNat/16=9) (width : args.length=4)
  | path (family : h.toNat/16=7) (width : args.length=5)
  | sum (family : h.toNat/16=10) (width : args.length=3)
  | hash (field : UInt8) (tail tags : Bytes) (family : h.toNat/16=1)
      (shape : WalkHashOps.HashArgs field tail tags) (bytes : args=field::tail)
  | vector (base : Nat) (n : UInt8) (family : (h.toNat/16=6 ∧ base=0) ∨
      (h.toNat/16=14 ∧ base=4)) (count : args[base]?=some n) (width : args.length=base+1+n.toNat)
  | equal (family : h.toNat/16=12) (dst : h≠207) (rhs : WalkEqual.Right) (bytes : args=rhs.wire)

theorem fixed {n : Nat} {xs args rest : Bytes} (p : Wire.fixed n xs=some (.op args rest)) :
    args=xs.take n ∧ args.length=n ∧ n≤xs.length := by
  rw [Wire.CPolicyFrame.fixed_prefix] at p
  split at p <;> try (cases p;done)
  cases p
  simp_all

private theorem vectorArgs (base : Nat) (xs args rest : Bytes) (p : Wire.vector base xs=some (.op args rest)) :
    ∃ n : UInt8,args[base]?=some n ∧ args.length=base+1+n.toNat := by
  unfold Wire.vector at p
  cases count : xs[base]? with
  | none => simp [count] at p
  | some n =>
    simp [count] at p
    obtain ⟨rfl,length,_⟩ := fixed p
    exact ⟨n,by rw [List.getElem?_take_of_lt (by omega)];exact count,length⟩

private theorem equal (h : UInt8) (xs args rest : Bytes) (family : h.toNat/16=12)
    (p : Wire.frame h xs=some (.op args rest)) : Core h args := by
  simp only [Wire.frame,family,pure] at p
  split at p <;> try (cases p;done)
  rename_i dst
  cases xs with
  | nil => contradiction
  | cons b xs =>
    by_cases lit : b=255
    · subst b
      cases xs with
      | nil => contradiction
      | cons n xs =>
        change Wire.fixed (2+n.toNat) (255::n::xs)=some (.op args rest) at p
        obtain ⟨rfl,_,bound⟩ := fixed p
        have fits : n.toNat≤xs.length := by simp only [List.length_cons] at bound;omega
        refine .equal family dst (.literal n (xs.take n.toNat) (by simp [fits])) ?_
        rw [show 2+n.toNat=n.toNat+2 by omega];rfl
    · have byte : (b != 255)=true := by simp [lit]
      simp only [byte,if_true] at p
      obtain ⟨rfl,_,_⟩ := fixed p
      exact .equal family dst (.selected b lit) rfl

/-- Markers and structured control never become ordinary atoms, even
when they appear in an unselected branch or a zero-count repeat. -/
theorem core (h : UInt8) (xs args rest : Bytes) (other : h.toNat/16≠11)
    (p : (if h.toNat/16=1 then ReleaseHashFields.frame xs else
        if h.toNat/16=2 then ReleaseConstantFields.frame xs else
        if h.toNat/16=3 then ReleaseSliceFields.frame .short [] xs else Wire.frame h xs)=some (.op args rest)) : Core h args := by
  split at p
  · obtain ⟨field,tail,tags,eq,shape⟩ := WalkHashOps.HashArgs.framed p
    exact .hash field tail tags (by assumption) shape eq
  rename_i otherHash
  split at p
  · rcases ReleaseConstantFields.scanned p with bad | ⟨_,_,eq,_,shape⟩
    · contradiction
    · cases eq; exact .literal (by assumption) shape
  rename_i otherConstant
  split at p
  · obtain ⟨raw,_,fields,eq,_,size,decoded⟩ := ReleaseSliceFields.operands p
    cases eq
    exact .slice fields (by assumption) size decoded
  rename_i otherSlice
  let family := h.toNat/16
  have bound : family<16 := by dsimp [family];have := h.toNat_lt;omega
  have group : family=0 ∨ family=1 ∨ family=2 ∨ family=3 ∨ family=4 ∨ family=5 ∨ family=6 ∨ family=7 ∨
      family=8 ∨ family=9 ∨ family=10 ∨ family=12 ∨ family=13 ∨ family=14 ∨ family=15 := by dsimp [family] at *;omega
  rcases group with g|g|g|g|g|g|g|g|g|g|g|g|g|g|g <;> change h.toNat/16=_ at g
  · simp only [Wire.frame,g] at p;exact .one (.inl g) (fixed p).2.1
  · contradiction
  · simp [Wire.frame,g] at p
  · contradiction
  · simp only [Wire.frame,g] at p;exact .fixed4 (.inl g) (fixed p).2.1
  · simp only [Wire.frame,g,pure] at p
    split at p <;> try (cases p;done)
    split at p <;> try (cases p;done)
    simp [Option.bind_eq_some_iff] at p
  · simp only [Wire.frame,g] at p;obtain ⟨n,a,b⟩ := vectorArgs _ _ _ _ p;exact .vector 0 n (.inl ⟨g,rfl⟩) a b
  · simp only [Wire.frame,g] at p;exact .path g (fixed p).2.1
  · simp [Wire.frame,g] at p
  · simp only [Wire.frame,g] at p;exact .fixed4 (.inr g) (fixed p).2.1
  · simp only [Wire.frame,g] at p;exact .sum g (fixed p).2.1
  · exact equal h xs args rest g p
  · simp only [Wire.frame,g] at p;exact .one (.inr g) (fixed p).2.1
  · simp only [Wire.frame,g] at p;obtain ⟨n,a,b⟩ := vectorArgs _ _ _ _ p;exact .vector 4 n (.inr ⟨g,rfl⟩) a b
  · simp [Wire.frame,g] at p

end RegScript.NanoBase.ScannedOperands
