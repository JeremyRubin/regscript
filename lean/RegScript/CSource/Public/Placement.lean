import RegScript.CSource.Public.Relocation
import RegScript.CSource.Memory.Placement

namespace RegScript.CSource.Public
open CellWrite (FlatMemory Placement Represents)
open PooledEntry ReleasePublic
open Workspace (Allocator Cleanup)
open DeclaredWorkspace (Workspace)

/-- Materialize the caller's immutable witness for the wrapper model.
This defines the supplied input, independent of which bytes a particular
execution will inspect before returning. -/
def witness {cap : Nat → Nat} (l : Placement cap) (ram : FlatMemory)
    (spans : List CellWrite.Span) : Option (List Bytes) :=
  spans.mapM fun s => (List.range s.len).mapM fun i => l.load ram (s.data.map (·.add i))

variable {mem : CellWrite.Memory σ} {spans : List CellWrite.Span}
  (valid : ∀ s ∈ spans, s.valid mem)
include valid

theorem witness_eq {l : Placement mem.capacity} {ram : FlatMemory} (image : Represents mem l ram) :
    witness l ram spans = some (spans.map (·.bytes mem)) := by
  induction spans with
  | nil => rfl
  | cons s tail ih =>
    obtain ⟨inside,rest⟩ := List.forall_mem_cons.mp valid
    rw [witness,List.mapM_cons,image.read s,CellWrite.Span.read_eq inside]
    have next := ih rest
    unfold witness at next
    rw [next]; rfl

variable (a : Allocator) (c : Cleanup) (m : Machine) (w : Workspace) (auth : Auth)

/-- One exit for all witness placements and all workspaces with the
same allocation outcomes. Slot counts, prior errors and unused bytes
may vary. The host, execution read schedule and witness are fixed. -/
theorem pooled_placed (physical : Nat) (ticks : Option UInt32) (out : Option Receipt) :
    ∃ exit : Exit, ∀ (l : Placement mem.capacity) (ram : FlatMemory), Represents mem l ram →
      ∀ (v : Workspace), SameSupply w v → ∀ (bytes : Nat) (prior : Bool),
      ∃ items result, witness l ram spans = some items ∧
        StrictEntry a c m v bytes (Workspace.finalFields prior v.residentSlots) auth items
          (run .pooled pooledCode.val ⟨items.length,physical⟩ ticks out) result ∧
        result.value = exit := by
  let items := spans.map (·.bytes mem)
  obtain ⟨base,h,_⟩ := pooled_defined a c m w (a.header + w.residentSlots * w.cellWidth)
    false auth items physical ticks out
  refine ⟨base.value,?_⟩
  intro l ram image v same bytes prior
  obtain ⟨next,k,_⟩ := pooled_defined a c m v bytes prior auth items physical ticks out
  refine ⟨items,next,witness_eq valid image,k,?_⟩
  have left := h.1
  have right := k.1
  rw [pooled_code,execute_pooled] at left right
  simp only [pooledFailure,same.request,Option.some.injEq] at left right
  rw [← left,← right]
  rfl

theorem standalone_placed (out : Option Receipt) (plain : m.schedule = none) :
    ∃ exit : Exit, ∀ (l : Placement mem.capacity) (ram : FlatMemory), Represents mem l ram →
      ∀ (v : Workspace), SameSupply w v → ∀ (bytes : Nat) (prior : Bool),
      ∃ items result, witness l ram spans = some items ∧
        StrictEntry a c m v bytes (Workspace.finalFields prior v.residentSlots) auth items
          (run .standalone standaloneCode.val ⟨items.length,0⟩ none out) result ∧
        result.value = exit := by
  let items := spans.map (·.bytes mem)
  obtain ⟨base,h,_⟩ := standalone_defined a c m w (a.header + w.residentSlots * w.cellWidth)
    false auth items out plain
  refine ⟨base.value,?_⟩
  intro l ram image v same bytes prior
  obtain ⟨next,k,_⟩ := standalone_defined a c m v bytes prior auth items out plain
  refine ⟨items,next,witness_eq valid image,k,?_⟩
  have left := h.1
  have right := k.1
  rw [standalone_code,execute_standalone _ _ _ _ _ _ _ _ _ _ plain] at left right
  simp only [same.request,Option.some.injEq] at left right
  rw [← left,← right]

end RegScript.CSource.Public
