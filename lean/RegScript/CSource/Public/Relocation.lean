import RegScript.CSource.Public.Defined

namespace RegScript.CSource.Public
open PooledEntry ReleasePublic
open Workspace (Allocator Cleanup Storage)
open DeclaredWorkspace (Workspace)

/-- Storage may be resident in one run and separately allocated in the
other. Require only the same answer about failed bank requests. -/
def SameSupply (x y : Workspace) : Prop :=
  ∀ arrays bytes, 0 < bytes → bytes ≤ 520000 →
    BatchCursor.denied x arrays bytes = BatchCursor.denied y arrays bytes

namespace SameSupply
variable {x y : Workspace}

theorem available (a : x.available) (b : y.available) : SameSupply x y := by
  intro arrays bytes lo hi
  obtain ⟨_,left⟩ := a bytes hi lo
  obtain ⟨_,right⟩ := b bytes hi lo
  simp [BatchCursor.denied,left,right]

/-- Offsets, initial bytes and the contents of newly allocated memory
may differ. Constructor size and allocator success are held fixed. -/
theorem backing (s t : Storage) (slots : Nat)
    (policy : ∀ n, 0 < n → n ≤ 520000 → (s.malloc n).isNone = (t.malloc n).isNone) :
    SameSupply (Workspace.backing s slots) (Workspace.backing t slots) := by
  intro arrays n lo hi
  simp only [Workspace.backing,BatchCursor.denied,policy n lo hi]
  rfl

theorem denied (supply : SameSupply x y) (program : Bytes) (ticks : Nat) :
    PhysicalBody.denied x program ticks = PhysicalBody.denied y program ticks := by
  unfold PhysicalBody.denied
  cases parsed : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    obtain ⟨bound,positive⟩ := DeclaredWorkspace.allocation_bounds parsed
    have same : PhysicalBody.deniedIn x d = PhysicalBody.deniedIn y d := by
      unfold PhysicalBody.deniedIn
      split
      · by_cases pos : 0 < DeclaredWorkspace.arenaBytes d
        · exact supply _ _ pos bound
        have off : d.banks.any ReleaseDirectory.Bank.array = false := by
          cases h : d.banks.any ReleaseDirectory.Bank.array with
          | false => rfl
          | true => exact (pos (positive h)).elim
        simp [BatchCursor.denied,off,show DeclaredWorkspace.arenaBytes d = 0 by omega]
      · rfl
    simp only [bind,Option.bind_some,same]

/-- The actual physical report agrees even across different choices of
cursor byte order, scratch storage and bank placement. -/
theorem report (supply : SameSupply x y) (a b : BatchCursor.Order)
    (s t : Driver.Scratch) (host : ReleaseMachine.Host) (program stream : Bytes)
    (entry : Receipt) (size : program.length ≤ 4000000) :
    PhysicalBody.report Physical.checkedEngine a x s host program stream entry =
    PhysicalBody.report Physical.checkedEngine b y t host program stream entry := by
  rw [Physical.checkedEngine_eq,
    PhysicalBody.report_eq _ Physical.main_agrees Physical.engine_cells _ _ _ _ _ _ _ size,
    PhysicalBody.report_eq _ Physical.main_agrees Physical.engine_cells _ _ _ _ _ _ _ size,
    supply.denied]

theorem request (supply : SameSupply x y) (m : Machine) (auth : Auth) (items : List Bytes)
    (physical : Nat) (ticks : Option UInt32) :
    failedRequest m x auth items physical ticks = failedRequest m y auth items physical ticks := by
  simp only [failedRequest,fundedRequest,Machine.denied,supply.denied]

end SameSupply

section
variable (a : Allocator) (fits : a.fits) (pre : UInt64)
  (s t : Storage) (policy : ∀ n, 0 < n → n ≤ 520000 → (s.malloc n).isNone = (t.malloc n).isNone)
  (c : Cleanup) (order : BatchCursor.Order) (scratch : Driver.Scratch)
  (host : ReleaseMachine.Host) (auth : Auth) (items : List Bytes)
include fits policy

/-- Vary the workspace payload offset and every initial byte. Preserve
the full lifetime result, including error status and destruction. -/
theorem pooled_relocated (physical : Nat) (ticks : Option UInt32) (out : Option Receipt) :
    let m : Machine := ⟨order,scratch,host,none⟩
    let go := fun mem bytes fields => verifyWithMemory a c m mem bytes fields auth items
      (run .pooled pooledCode.val ⟨items.length,physical⟩ ticks out)
    Workspace.withMemory a pre s c go = Workspace.withMemory a pre t c go := by
  intro m go
  rw [resident_pooled a fits pre s, resident_pooled a fits pre t]
  simp only [pooledFailure,(SameSupply.backing s t (15 + pre.toNat) policy).request]
  rfl

theorem standalone_relocated (out : Option Receipt) :
    let m : Machine := ⟨order,scratch,host,none⟩
    let go := fun mem bytes fields => verifyWithMemory a c m mem bytes fields auth items
      (run .standalone standaloneCode.val ⟨items.length,0⟩ none out)
    Workspace.withMemory a pre s c go = Workspace.withMemory a pre t c go := by
  intro m go
  rw [resident_standalone a fits pre s, resident_standalone a fits pre t,
    (SameSupply.backing s t (15 + pre.toNat) policy).request]

end
end RegScript.CSource.Public
