import RegScript.CSource.Physical.ReadDefined
import RegScript.CSource.Physical.StoreDefined

namespace RegScript.CSource
open CellWrite ResidentRegisters
open DeclaredBanks (Table Descriptor borrow_backed slots_fits)
open BatchCursor (Storage)

namespace ResidentRegisters

/-- The bank may follow the fifteen register cells or occupy its own
allocation. Translate bank pointers by their offset from the old origin.
Register pointers precede a shared bank and stay at the same address. -/
def ValueInput.relocate (src dst : Storage) : ValueInput → ValueInput
  | .pointer p n =>
    if p.block = src.origin.block ∧ src.origin.offset ≤ p.offset then
      .pointer (dst.origin.add (p.offset - src.origin.offset)) n
    else .pointer p n
  | x => x

theorem ValueInput.names.relocate {f : File} {t : Table} {src : Storage} {v : Bytes}
    {x : ValueInput} (named : x.names f src t v) (dst : Storage) :
    (x.relocate src dst).names f dst t v := by
  cases x with
  | buffer _ | digest _ _ => exact named
  | pointer p n =>
    rcases named with ⟨r,rfl,rfl,read⟩ | ⟨old,valid,same,id,d,i,found,live,rfl,rfl,read⟩
    · have below : ¬ ((layout.ptr r.val).block = src.origin.block ∧
          src.origin.offset ≤ (layout.ptr r.val).offset) := by
        have := r.isLt
        rcases src.separated with base | base <;> simp [address,base] <;> omega
      rw [ValueInput.relocate,if_neg below]
      exact Or.inl ⟨r,rfl,rfl,read⟩
    · simp only [ValueInput.relocate,Pointer.add,Nat.le_add_right,and_self,if_true,
        Nat.add_sub_cancel_left]
      exact Or.inr ⟨old,valid,same,id,d,i,found,live,rfl,rfl,read⟩

end ResidentRegisters

namespace Physical
variable {ctx : Invocation}

def Machine.relocateBanks (s : Machine ctx) (b : Storage) : Machine {ctx with backing := b} :=
  {s with}

theorem view_relocated (s : Machine ctx) (b : Storage) (slots : b.slots = ctx.backing.slots) :
    view (s.relocateBanks b) = view s := by
  simp only [view,Machine.relocateBanks,slots]

private theorem peek_table (s : Machine ctx) (id age : Nat) :
    checkedPeek s id age = some (s.table.peek id age) := by
  simp only [peek_defined,peek,s.cells.peek_eq ctx.backing s.valid s.fits s.bound]
  cases s.table.peek id age <;> rfl

theorem peek_relocated (s : Machine ctx) (b : Storage) (id age : Nat) :
    checkedPeek (s.relocateBanks b) id age = checkedPeek s id age := by
  rw [peek_table,peek_table]
  rfl

private theorem value_named (s : Machine ctx) {x : ValueInput} {v : Bytes}
    (named : x.names s.cells ctx.backing s.table v) : s.value x = v := by
  cases x with
  | buffer _ | digest _ _ => exact named
  | pointer p n =>
    unfold Machine.value
    rcases named with ⟨r,rfl,rfl,rfl⟩ | ⟨old,valid,same,id,d,i,found,live,rfl,rfl,rfl⟩
    · have read := s.cells.input_bytes ctx.backing ctx.bankBytes s.table r
      rw [s.cells.input_eq,Option.map_some] at read
      exact Option.some.inj read
    · obtain ⟨_,_,_,range,hi⟩ := borrow_backed valid (slots_fits same s.fits) s.bound
        (List.mem_of_getElem? found) live
      rw [show s.table.arena = old.arena from congrArg Prod.fst same]
      exact (bank_span (b := ctx.backing) s.cells old.arena (Nat.le_trans range hi)).2

theorem Machine.live.relocate {s : Machine ctx} {x : ValueInput} (live : s.live x) (b : Storage) :
    (s.relocateBanks b).live (x.relocate ctx.backing b) := by
  have named := ValueInput.names.relocate live b
  rw [Machine.live,value_named (s.relocateBanks b) named]
  exact named

theorem value_relocated (s : Machine ctx) (b : Storage) {x : ValueInput} (live : s.live x) :
    checkedValue (s.relocateBanks b) (x.relocate ctx.backing b) = checkedValue s x := by
  rw [value_defined s live,value_defined _ (live.relocate b),
    value_named (s.relocateBanks b) (ValueInput.names.relocate live b)]

/-- Equality includes all bytes outside the updated slot. A captured
source may overlap that slot even after the bank moves. -/
theorem store_relocated (s : Machine ctx) (b : Storage) {x : ValueInput} (live : s.live x)
    {d : Descriptor} (member : d ∈ s.table.banks) {i : Nat} (within : i ≤ d.shape.capacity)
    (size : (s.value x).length ≤ d.shape.width) :
    s.cells.checkedStoreInput b ctx.bankBytes s.table.arena d i (x.relocate ctx.backing b) =
      s.cells.checkedStoreInput ctx.backing ctx.bankBytes s.table.arena d i x := by
  have named := ValueInput.names.relocate live b
  rw [s.cells.storeInput_defined b s.valid s.fits s.bound member within named size,
      s.cells.storeInput_defined ctx.backing s.valid s.fits s.bound member within live size,
      s.cells.storeInput_eq b s.valid s.fits s.bound member within named size,
      s.cells.storeInput_eq ctx.backing s.valid s.fits s.bound member within live size,
      s.cells.store_eq b s.valid s.fits s.bound member within size,
      s.cells.store_eq ctx.backing s.valid s.fits s.bound member within size]

theorem push_relocated (s : Machine ctx) (b : Storage) {x : ValueInput} (live : s.live x)
    (id : Nat) (ow : Bool) :
    s.cells.checkedPush b ctx.bankBytes s.table id ow (x.relocate ctx.backing b) =
      s.cells.checkedPush ctx.backing ctx.bankBytes s.table id ow x := by
  have named := ValueInput.names.relocate live b
  rw [s.cells.push_defined b s.valid s.fits s.bound id ow named,
      s.cells.push_defined ctx.backing s.valid s.fits s.bound id ow live,
      s.cells.push_eq b s.valid s.fits s.bound id ow named,
      s.cells.push_eq ctx.backing s.valid s.fits s.bound id ow live]

theorem replace_relocated (s : Machine ctx) (b : Storage) {x : ValueInput} (live : s.live x)
    (id age : Nat) :
    s.cells.checkedReplace b ctx.bankBytes s.table id age (x.relocate ctx.backing b) =
      s.cells.checkedReplace ctx.backing ctx.bankBytes s.table id age x := by
  have named := ValueInput.names.relocate live b
  rw [s.cells.replace_defined b s.valid s.fits s.bound id age named,
      s.cells.replace_defined ctx.backing s.valid s.fits s.bound id age live,
      s.cells.replace_eq b s.valid s.fits s.bound id age named,
      s.cells.replace_eq ctx.backing s.valid s.fits s.bound id age live]

end Physical
end RegScript.CSource
