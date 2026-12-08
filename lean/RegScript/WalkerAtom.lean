import RegScript.Execute
import RegScript.COperand

namespace RegScript.Walker
open VM

/-- READ with an absolute cursor over an immutable witness. A successful
read writes the selected register or pushes onto the main stack. -/
def readAt (st : Machine) (witness : Bytes) (pos dst : Nat) (count : UInt8) : Option Machine := do
  let endPos := pos + count.toNat
  guard (count != 0 && endPos ≤ witness.length)
  let value := (witness.drop pos).take count.toNat
  let rest := witness.drop endPos
  if dst < 15 then
    return { st with
      stream := rest
      registers := fun r => if r.val = dst then value else st.registers r }
  guard (dst = 15 && st.stack.length + st.alt.length < 1000)
  return { st with stream := rest, stack := value :: st.stack }

theorem readAt_eq (ctx : Context) (iteration : Option Nat) (st : Machine)
    (witness : Bytes) (pos : Nat) (header count : UInt8)
    (valid : pos ≤ witness.length) (family : header.toNat / 16 = 0) :
    readAt st witness pos (header.toNat % 16) count =
      base ctx iteration header [count] {st with stream := witness.drop pos} := by
  have cap : count.toNat ≤ 520 := by have := count.toNat_lt; omega
  have fits : count.toNat ≤ witness.length - pos ↔ pos + count.toNat ≤ witness.length := by omega
  by_cases empty : count = 0 <;>
    by_cases span : pos + count.toNat ≤ witness.length <;>
    simp [readAt, base, family, guard, Machine.read, Machine.write, empty, cap, fits, span, failure]

/-- Named cells are already present in the logical state. The other source
selectors use the scalar length and byte functions of the resident VM. -/
private def operand (st : Machine) (inLoop : Bool) (ordinal sel : UInt8) : Option Bytes :=
  if h : sel.toNat < 15 then some (st.registers ⟨_, h⟩)
  else
    let size := operandSize sel inLoop 0
    if size = 65535 then none
    else some (List.replicate size.toNat (operandByte sel ordinal 0))

private theorem operand_eq (st : Machine) (inLoop : Bool) (ordinal sel : UInt8) :
    operand st inLoop ordinal sel =
      st.source (if inLoop then some ordinal.toNat else none) sel := by
  by_cases named : sel.toNat < 15
  · simp [operand, Machine.source, named]
  simp only [operand, dif_neg named]
  have size := operandSize_correct st sel ordinal inLoop 0 (by
    change ((if h : sel.toNat < 15 then st.registers ⟨_,h⟩ else []).length) = 0
    simp [named]) (by decide)
  cases read : st.source (if inLoop then some ordinal.toNat else none) sel with
  | none =>
    simp only [read, Option.map_none] at size
    split at size <;> simp_all
  | some bytes =>
    simp only [read, Option.map_some] at size
    split at size
    · contradiction
    · rename_i valid
      simp only [valid, if_false, Option.some.injEq]
      have len := Option.some.inj size
      apply List.ext_getElem
      · simpa using len.symm
      · intro i hi hv
        have hb := operandByte_correct st sel ordinal inLoop bytes i read hv
        change bytes[i] = operandByte sel ordinal
          (((if h : sel.toNat < 15 then st.registers ⟨_,h⟩ else [])[i]?).getD 0) at hb
        simpa [named] using hb.symm

private def source (st : Machine) (iteration : Option Nat) (sel : UInt8) : Option Bytes :=
  operand st iteration.isSome (UInt8.ofNat (iteration.getD 0)) sel

private theorem source_eq (st : Machine) (iteration : Option Nat) (sel : UInt8) :
    source st iteration sel = st.source iteration sel := by
  cases iteration with
  | none => exact operand_eq st false 0 sel
  | some i =>
    rw [source, operand_eq]
    have low : UInt8.ofNat (i % 256) = UInt8.ofNat i := UInt8.ofNat_mod_size
    simp [Machine.source, low]

private def compare (st : Machine) (a b : Bytes) : Option Machine := do
  guard (a == b)
  let cost := units a.length
  guard (cost ≤ st.work)
  return {st with work := st.work - cost}

private theorem compare_eq (st : Machine) (a b : Bytes) :
    compare st a b = (do
      let paid ← st.debit (units (max a.length b.length))
      guard (a == b)
      return paid) := by
  by_cases eq : a = b
  · subst b
    simp [compare, Machine.debit, guard]
    split <;> rfl
  · by_cases budget : units (max a.length b.length) ≤ st.work <;>
      simp [compare, Machine.debit, guard, eq, failure, budget]

private def verifyEqual (st : Machine) (iteration : Option Nat) (dst : Nat) :
    Bytes → Option Machine
  | [] => none
  | sel :: rest => do
    let left ← source st iteration (UInt8.ofNat dst)
    if sel = 0xff then
      let n :: literal := rest | none
      guard (literal.length == n.toNat)
      compare st left literal
    else
      guard rest.isEmpty
      compare st left (← source st iteration sel)

private theorem verifyEqual_eq (ctx : Context) (st : Machine) (iteration : Option Nat)
    (header : UInt8) (args : Bytes) (family : header.toNat / 16 = 12) :
    verifyEqual st iteration (header.toNat % 16) args = base ctx iteration header args st := by
  cases args with
  | nil => simp [verifyEqual, base, family]
  | cons sel rest =>
    by_cases literal : sel = 0xff <;> cases rest <;>
      simp [verifyEqual, base, family, source_eq, literal, compare_eq, guard, failure]

/-- One ordinary instruction after the common dispatch debit. -/
def atom (ctx : Context) (frame : ExecFrame) (offset : Nat) (header : UInt8)
    (args : Bytes) (paid : Machine) : Option Machine :=
  let family := header.toNat / 16
  if family = 11 then policy ctx frame offset (header.toNat % 16) args paid
  else if family = 0 then
    match args with
    | [n] => readAt paid paid.stream 0 (header.toNat % 16) n
    | _ => none
  else if family = 12 then verifyEqual paid frame.ordinals.head? (header.toNat % 16) args
  else base ctx frame.ordinals.head? header args paid

theorem atom_eq (ctx : Context) (frame : ExecFrame) (offset : Nat) (header : UInt8)
    (args : Bytes) (paid : Machine) :
    atom ctx frame offset header args paid =
      if header.toNat / 16 = 11 then policy ctx frame offset (header.toNat % 16) args paid
      else base ctx frame.ordinals.head? header args paid := by
  by_cases policyFamily : header.toNat / 16 = 11
  · simp [atom, policyFamily]
  by_cases readFamily : header.toNat / 16 = 0
  · simp only [atom, readFamily, if_true]
    cases args with
    | nil => simp [base, readFamily]
    | cons n tail =>
      cases tail with
      | nil => simpa using readAt_eq ctx frame.ordinals.head? paid paid.stream 0 header n
                  (Nat.zero_le _) readFamily
      | cons => simp [base, readFamily]
  by_cases checkFamily : header.toNat / 16 = 12
  · simpa [atom, policyFamily, readFamily, checkFamily] using
      verifyEqual_eq ctx paid frame.ordinals.head? header args checkFamily
  · simp [atom, policyFamily, readFamily, checkFamily]

end RegScript.Walker
