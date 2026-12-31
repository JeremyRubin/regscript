import RegScript.CSource.Header.Execution
import RegScript.Extensions.Instructions

namespace RegScript.CSource.Physical.ActiveDispatch
open Extensions

/-- Use the predicate extracted from packed_instruction before any marker
or policy tests. CHAIN reaches the hash switch through the base arm. -/
private def primary (h : UInt8) : Option Extensions.Opcode :=
  let table := HeaderProgram.selected.dispatch
  let family := h.toNat >>> table.shift
  let dst := h.toNat &&& table.mask
  if table.primary ⟨h.toNat,family,dst,5⟩ then
    if family = 1 then some .stream
    else if family = 6 then some .join
    else if h = 0x5f then some .trim
    else some .loadPath
  else if family = 14 then some .chain
  else none

private theorem primary_eq (h : UInt8) :
    primary h =
      if h = 0x5f then some .trim
      else if h = 0xcf then some .loadPath
      else if h.toNat / 16 = 1 then some .stream
      else if h.toNat / 16 = 6 then some .join
      else if h.toNat / 16 = 14 then some .chain
      else none := by
  have split := Prod.mk.inj (HeaderDispatch.split_eq h)
  simp only [primary,HeaderProgram.selected_eq,HeaderProgram.program,HeaderDispatch.primary_eq,
    split.1,split.2,Bool.or_eq_true,beq_iff_eq]
  by_cases trim : h = 0x5f
  · subst h; rfl
  by_cases load : h = 0xcf
  · subst h; rfl
  have a : h.toNat ≠ 0x5f := fun eq => trim (UInt8.toNat_inj.mp eq)
  have b : h.toNat ≠ 0xcf := fun eq => load (UInt8.toNat_inj.mp eq)
  by_cases stream : h.toNat / 16 = 1 <;> by_cases join : h.toNat / 16 = 6 <;>
    simp only [a,b,trim,load,stream,join,false_or,true_or,or_true,↓reduceIte]

private def policy (args : Bytes) : Option Extensions.Opcode :=
  match args.head? with
  | some 0x30 => some .txGet
  | some 0x32 => some .tapBranch
  | _ => none

private def constants (args : Bytes) : Option Extensions.Opcode :=
  match args with
  | escape :: id :: _ => if escape = 0xff ∧ 16 ≤ id ∧ id ≤ 22 then some .initial else none
  | _ => none

def opcode (h : UInt8) (args : Bytes) : Option Extensions.Opcode :=
  if let some op := primary h then some op
  else HeaderProgram.ordinary h (fun _ => policy args)
    (fun family _ => if family = 2 then constants args else none)

theorem opcode_eq (h : UInt8) (args : Bytes) : opcode h args = Extensions.opcode h args := by
  rw [opcode,primary_eq]
  simp only [HeaderProgram.ordinary_eq]
  rfl

end RegScript.CSource.Physical.ActiveDispatch
