import RegScript.Base

namespace RegScript.VM

/-- A C group reads an ascending physical suffix of the stack. In the VM
the stack is top first and the corresponding emitted group is reversed. -/
theorem segment_group (stack : List Bytes) (k j : Nat)
    (depth : k ≤ stack.length) (part : j < k) :
    (stack.take k).reverse[j]? = stack[k - 1 - j]? := by
  have h : (stack.take k).length = k := by simp [Nat.min_eq_left depth]
  have bound : k - 1 - j < k := by omega
  rw [List.getElem?_eq_getElem (by simpa [h] using part), List.getElem_reverse]
  simp [h, Nat.sub_sub]

/-- Forward segment order used by the C output array. -/
def collectSegments (st : Machine) (it : Option Nat) : Bytes → List Bytes → List Bytes →
    Option (List Bytes × List Bytes)
  | [], stack, parts => some (parts, stack)
  | sel :: tail, stack, parts => do
    if 128 ≤ sel.toNat && sel.toNat ≤ 191 then
      let k := sel.toNat - 128 + 1
      guard (k ≤ stack.length && parts.length + k ≤ 64)
      collectSegments st it tail (stack.drop k) (parts ++ (stack.take k).reverse)
    else
      guard (parts.length < 64)
      let value ← st.source it sel
      collectSegments st it tail stack (parts ++ [value])

private def reverseStep (st : Machine) (it : Option Nat) (sel : UInt8)
    (state : List Bytes × List Bytes) : Option (ForInStep (List Bytes × List Bytes)) := do
  let (stack, rev) := state
  if 128 ≤ sel.toNat && sel.toNat ≤ 191 then
    let k := sel.toNat - 128 + 1
    guard (k ≤ stack.length && rev.length + k ≤ 64)
    return .yield (stack.drop k, stack.take k ++ rev)
  else
    guard (rev.length < 64)
    let value ← st.source it sel
    return .yield (stack, value :: rev)

private theorem forward_loop (st : Machine) (it : Option Nat) (sels : Bytes) (stack rev : List Bytes) :
    ForIn.forIn sels (stack,rev) (reverseStep st it) =
      (collectSegments st it sels stack rev.reverse).map (fun (parts, rest) => (rest, parts.reverse)) := by
  induction sels generalizing stack rev with
  | nil => simp [collectSegments]
  | cons sel tail ih =>
    by_cases g : 128 ≤ sel.toNat ∧ sel.toNat ≤ 191
    · by_cases f : sel.toNat - 128 + 1 ≤ stack.length ∧ rev.length + (sel.toNat - 128 + 1) ≤ 64
      · simpa [collectSegments, reverseStep, g, f, guard] using
          ih (stack.drop (sel.toNat - 128 + 1)) (stack.take (sel.toNat - 128 + 1) ++ rev)
      · simp [collectSegments, reverseStep, g, f, guard]
        rfl
    · by_cases f : rev.length < 64
      · cases value : st.source it sel with
        | none => simp [collectSegments, reverseStep, g, f, guard, value]
        | some v => simpa [collectSegments, reverseStep, g, f, guard, value] using ih stack (v :: rev)
      · simp [collectSegments, reverseStep, g, f, guard]
        rfl

/-- The concrete interface returns the positive-order array, the residual
top-first stack, and a debit for each of selectors and resulting spans. -/
theorem segments_forward (st : Machine) (it : Option Nat) (count : UInt8) (sels : Bytes) :
    segments st it count sels = (do
      guard (count.toNat == sels.length && sels.length ≤ 64)
      let paid ← st.debit (units sels.length)
      let (parts, stack) ← collectSegments paid it sels paid.stack []
      let done ← paid.debit (units parts.length)
      pure (parts, { done with stack })) := by
  change (do
      guard (count.toNat == sels.length && sels.length ≤ 64)
      let paid ← st.debit (units sels.length)
      let (stack, rev) ← ForIn.forIn sels (paid.stack, []) (reverseStep paid it)
      let done ← paid.debit (units rev.length)
      pure (rev.reverse, { done with stack })) = _
  by_cases size : count.toNat = sels.length ∧ sels.length ≤ 64
  · cases st.debit (units sels.length) with
    | none => simp [size, guard]
    | some paid =>
      simp [size, guard, forward_loop]
      cases collectSegments paid it sels paid.stack [] with
      | none => rfl
      | some pair => cases pair; simp
  · simp [guard, size]
    rfl

end RegScript.VM
