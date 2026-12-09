import RegScript.CSourcePolicyExecFrame

namespace RegScript.CSource.PolicyExec.Coverage
open Wire VM

private theorem fixedLength {n : Nat} {input args tail : Bytes}
    (h : fixed n input = some (.op args tail)) : args.length = n := by
  rw [CPolicyFrame.fixed_prefix] at h
  split at h
  · rename_i fits
    cases h
    simp [Nat.min_eq_left fits]
  · contradiction

private theorem compactWithin {args tail rest : Bytes} {n : Nat}
    (parsed : readCompact (args ++ tail) = some (n,rest)) (fits : compactWidth n ≤ args.length) :
    ∃ v, readCompact args = some (n,v) ∧ v.length = args.length - compactWidth n := by
  cases args with
  | nil =>
    have pos : 0 < compactWidth n := by
      unfold compactWidth
      grind
    simp at fits; omega
  | cons tag bs =>
    change readCompact (tag :: (bs ++ tail)) = _ at parsed
    obtain ⟨width,_⟩ := CPolicyFrame.prefix_width tag _ _ _ parsed
    have space : (CPolicyFrame.fieldWidth tag).toNat ≤ bs.length := by
      simp only [List.length_cons, width] at fits; omega
    rw [CPolicyFrame.compact_eq] at parsed ⊢
    refine ⟨bs.drop (CPolicyFrame.fieldWidth tag).toNat, ?_, ?_⟩
    · simp [CPolicyFrame.parseCompact, space, guard, List.take_append_of_le_length space,
        List.drop_append_of_le_length space, show (CPolicyFrame.fieldWidth tag).toNat ≤ bs.length + tail.length by omega,
        failure, Alternative.failure] at parsed ⊢
      split at parsed <;> simp_all
      all_goals split at parsed <;> simp_all
    · simp [width]; omega

private theorem literal {dst : Nat} {args tail : Bytes}
    (h : CPolicyFrame.framed 4 0 (args ++ tail) = some (.op (0 :: args) tail)) : Supports dst 0 args := by
  unfold CPolicyFrame.framed at h
  cases parse : readCompact (args ++ tail) with
  | none => simp [parse] at h
  | some pair =>
    rcases pair with ⟨n,rest⟩
    simp only [parse, Option.bind_eq_bind, Option.bind_some] at h
    have len := fixedLength h
    simp only [List.length_cons] at len
    obtain ⟨v, dec, length⟩ := compactWithin parse (by omega)
    exact .const dst args v n dec (by omega)

private theorem namedByte (tag : UInt8) (tail rest : Bytes) (n : Nat) (small : n ≤ 1)
    (parsed : readCompact (tag :: tail) = some (n,rest)) : tag.toNat = n := by
  obtain ⟨width,_⟩ := CPolicyFrame.prefix_width _ _ _ _ parsed
  have one : compactWidth n = 1 := by simp [compactWidth, show n < 253 by omega]
  have tiny : tag < 253 := by
    rw [one] at width
    have t : ∀ i : Fin 256, (CPolicyFrame.fieldWidth i.val.toUInt8).toNat = 0 →
        i.val.toUInt8 < 253 := by decide +kernel
    simpa using t ⟨tag.toNat, tag.toNat_lt⟩ (by simpa using (show (CPolicyFrame.fieldWidth tag).toNat = 0 by omega))
  simp [readCompact, tiny] at parsed
  exact parsed.1

private theorem load {args tail : Bytes}
    (h : CPolicyFrame.framed 6 0x23 (args ++ tail) = some (.op (0x23 :: args) tail)) :
    Supports 0 0x23 args := by
  unfold CPolicyFrame.framed at h
  cases full : args ++ tail with
  | nil => simp [full] at h
  | cons width bytes =>
    rw [full] at h
    by_cases nonzero : width ≠ 0
    · simp only [Option.bind_eq_bind, bne_iff_ne] at h
      rw [if_pos nonzero] at h
      have len := fixedLength h
      cases args with
      | nil => simp at len; omega
      | cons actual fields =>
        obtain ⟨eq, _⟩ := List.cons.inj full
        subst actual
        have size : fields.length = 6 * width.toNat := by simp at len; omega
        exact .load (.explicit width fields nonzero size)
    · have z : width = 0 := by simpa using nonzero
      subst width
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      cases parse : readCompact bytes with
      | none => simp [parse] at h
      | some pair =>
        rcases pair with ⟨n,rest⟩
        simp only [parse, bind, Option.bind_some] at h
        split at h
        · cases h
        · rename_i small
          have one : compactWidth n = 1 := by simp [compactWidth, show n < 253 by omega]
          have len := fixedLength h
          simp only [one, List.length_cons] at len
          cases args with
          | nil => simp at len
          | cons w more =>
            cases more with
            | nil => simp at len
            | cons tag rem =>
              have empty : rem = [] := by apply List.length_eq_zero_iff.mp; simpa using len
              subst rem
              obtain ⟨rfl, rfl⟩ := List.cons.inj full
              have id := namedByte tag tail rest n (by omega) parse
              have : tag = 0 ∨ tag = 1 := by
                have val : tag.toNat = 0 ∨ tag.toNat = 1 := by omega
                rcases val with l | r
                · exact Or.inl (UInt8.toNat_inj.mp l)
                · exact Or.inr (UInt8.toNat_inj.mp r)
              rcases this with rfl | rfl
              · exact .load .secp
              · exact .load .p521

private def fixedKinds : List UInt8 := [
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
  17,18,19,21,22,23,24,25,26,28,29,30,31,32,36,37,38,39,40,41]

private theorem lengths_one {args : Bytes} (h : args.length = 1) : ∃ a, args = [a] := by
  cases args with
  | nil => contradiction
  | cons a rest =>
    have empty : rest = [] := by apply List.length_eq_zero_iff.mp; simpa using h
    exact ⟨a, by rw [empty]⟩

private theorem lengths_two {args : Bytes} (h : args.length = 2) : ∃ a b, args = [a,b] := by
  cases args with
  | nil => contradiction
  | cons a rest =>
    obtain ⟨b, rfl⟩ := lengths_one (by simpa using h : rest.length = 1)
    exact ⟨a,b,rfl⟩

private theorem lengths_three {args : Bytes} (h : args.length = 3) : ∃ a b c, args = [a,b,c] := by
  cases args with
  | nil => contradiction
  | cons a rest =>
    obtain ⟨b,c,rfl⟩ := lengths_two (by simpa using h : rest.length = 2)
    exact ⟨a,b,c,rfl⟩

private theorem fixed {dst : Nat} {kind : UInt8} {args tail : Bytes}
    (selected : kind ∈ fixedKinds) (zero : CPolicyFrame.requiresZero kind = true → dst = 0)
    (h : CPolicyFrame.framed (CPolicyFrame.format kind).toNat kind (args ++ tail) =
      some (.op (kind :: args) tail)) : Supports dst kind args := by
  have fixedFormat : (CPolicyFrame.format kind).toNat < 4 := by
    have all : ∀ i : Fin 256, i.val.toUInt8 ∈ fixedKinds → (CPolicyFrame.format i.val.toUInt8).toNat < 4 := by
      decide +kernel
    simpa using all ⟨kind.toNat, kind.toNat_lt⟩ (by simpa using selected)
  have unframe (n : Nat) (nf : n < 4) : CPolicyFrame.framed n kind (args ++ tail) =
      Wire.fixed (n+1) (kind :: (args ++ tail)) := by
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  rw [unframe _ fixedFormat] at h
  have arity : args.length = (CPolicyFrame.format kind).toNat := by
    simpa only [List.length_cons, Nat.add_one_inj] using fixedLength h
  simp only [fixedKinds, List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (have z := zero (by decide); subst dst)
  all_goals first
    | (obtain rfl := List.length_eq_zero_iff.mp arity; constructor)
    | (obtain ⟨a,rfl⟩ := lengths_one arity; constructor)
    | (obtain ⟨a,b,rfl⟩ := lengths_two arity; constructor)
    | (obtain ⟨a,b,c,rfl⟩ := lengths_three arity; constructor)

private def classified (k : UInt8) : Prop := k ∈ fixedKinds ∨ k = 0 ∨
  k = 20 ∨ k = 27 ∨ k = 35 ∨ CPolicyFrame.format k = 8

private instance (k : UInt8) : Decidable (classified k) := inferInstanceAs (Decidable (_ ∨ _))

private theorem allKinds (kind : UInt8) : classified kind := by
  have table : ∀ i : Fin 256, classified i.val.toUInt8 := by decide +kernel
  simpa using table ⟨kind.toNat, kind.toNat_lt⟩

/-- Framing itself determines the ordinary policy operands. IF emits a
branch and unknown selectors emit an upgrade, so neither emits an op. -/
theorem of_frame {header kind : UInt8} {args tail : Bytes}
    (family : header.toNat / 16 = 11) (site : kind ≠ 27)
    (frame : Wire.frame header ((kind :: args) ++ tail) = some (.op (kind :: args) tail)) :
    Supports (header.toNat % 16) kind args := by
  change Wire.frame header (kind :: (args ++ tail)) = _ at frame
  rw [CPolicyFrame.instruction_eq _ _ _ family] at frame
  split at frame
  · cases frame
  · rename_i passed
    have zero (requires : CPolicyFrame.requiresZero kind = true) : header.toNat % 16 = 0 := by
      have h : header = 0xb0 := by simpa [requires] using passed
      subst header; rfl
    rcases allKinds kind with f | c | cond | sigSite | curve | upgrade
    · exact fixed f zero frame
    · subst kind; exact literal frame
    · subst kind
      change CPolicyFrame.framed 5 20 (args ++ tail) = _ at frame
      unfold CPolicyFrame.framed at frame
      simp only [bind] at frame
      split at frame <;> simp_all [Option.bind_eq_some_iff]
    · exact (site sigSite).elim
    · subst kind; rw [zero (by decide)]; exact load frame
    · rw [upgrade] at frame; cases frame

theorem sigSite_frame {header : UInt8} {args tail : Bytes}
    (family : header.toNat / 16 = 11)
    (h : Wire.frame header ((27 :: args) ++ tail) = some (.op (27 :: args) tail)) :
    header = 0xb0 ∧ ((∃ sel : UInt8, sel ≠ 0xfe ∧ args = [sel]) ∨ (∃ reg : UInt8, args = [0xfe,reg])) := by
  change Wire.frame header (27 :: (args ++ tail)) = _ at h
  rw [CPolicyFrame.instruction_eq _ _ _ family] at h
  split at h
  · cases h
  · rename_i passed
    have z : header = 0xb0 := by simpa [CPolicyFrame.requiresZero] using passed
    refine ⟨z, ?_⟩
    change Wire.fixed (if (args ++ tail).head? == some 0xfe then 3 else 2) _ = _ at h
    have len := fixedLength h
    cases args with
    | nil => split at len <;> cases len
    | cons a more =>
      by_cases save : a = 0xfe
      · subst a
        obtain ⟨reg, rfl⟩ := lengths_one (args := more) (by simpa using len)
        exact Or.inr ⟨_,rfl⟩
      · have empty : more = [] := by apply List.length_eq_zero_iff.mp; simpa [save] using len
        subst more
        exact Or.inl ⟨_,save,rfl⟩

end RegScript.CSource.PolicyExec.Coverage

