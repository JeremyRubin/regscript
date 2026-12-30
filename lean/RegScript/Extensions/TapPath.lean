import RegScript.Extensions.TxGet
import RegScript.ReleaseMachine
import RegScript.Compute
import RegScript.Hash

/-! Bulk access to an authenticated script path and a separate sorted
TapBranch fold over ordinary fixed-width bank entries. Operands have
already been resolved. Neither operation has an assigned header. -/
namespace RegScript.Extensions.TapPath

open ReleaseMachine

private def fixed32 (b : Bank) : Bool :=
  !b.shape.isVariable && b.shape.width == 32

/-- Replace the live range starting at slot zero. Requiring room for
every permitted depth makes capacity independent of the selected path. -/
def loadPath (ctx : TxGet.Context) (id input : Nat) : Op Unit := do
  let p ← liftM (ctx.path input)
  let b ← bank id
  guard (fixed32 b ∧ 128 ≤ b.shape.capacity)
  debit (1 + VM.units (32 * p.siblings.length))
  modify fun s => {s with dispatched := s.dispatched + 1}
  setBank id {b with values := p.siblings}

/-- Loading depends only on the bank shape, even after a partial fold. -/
theorem load_replaces {ctx : TxGet.Context} {id input : Nat} {s : State}
    {p : TxGet.AuthenticatedPath} {b : Bank}
    (selected : ctx.path input = some p) (target : s.banks[id]? = some b)
    (shape : fixed32 b ∧ 128 ≤ b.shape.capacity)
    (funded : 1 + VM.units (32 * p.siblings.length) ≤ s.remaining) :
    loadPath ctx id input s = some ((), {s with
      banks := s.banks.set id {b with values := p.siblings}
      remaining := s.remaining - (1 + VM.units (32 * p.siblings.length))
      dispatched := s.dispatched + 1}) := by
  simp [loadPath, bank, debit, setBank, selected, target, shape, funded,
    bind, StateT.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift,
    pure, guard, StateT.pure]
  rfl

def parent (a b : Bytes) :=
  Host.tagged Hash.sha256 "TapBranch" (if a < b then a ++ b else b ++ a)

/-- A fold has no transaction context. Consume the oldest entries,
leaving the remaining suffix available for a different starting node. -/
def tapBranch (dst : Register) (node : Bytes) (id count : Nat) : Op Unit := do
  let b ← bank id
  guard (fixed32 b ∧ node.length = 32 ∧ count ≤ 128 ∧ count ≤ b.values.length)
  debit (1 + Compute.path 128 count 0)
  let siblings := b.values.take count
  guard (siblings.all fun h => h.length == 32)
  let root := siblings.foldl parent node
  modify fun s => {s with
    dispatched := s.dispatched + 1
    hashCalls := s.hashCalls + count
    hashBlocks := s.hashBlocks + Compute.blocks 128 * count}
  setBank id {b with values := b.values.drop count}
  write dst.val root

private theorem byteCount (xs : List Bytes) (width : ∀ h ∈ xs, h.length = 32) :
    xs.flatten.length = 32 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at width
    simp [width.1, ih width.2, Nat.mul_succ, Nat.add_comm]

theorem copy_bound (p : TxGet.AuthenticatedPath) :
    p.siblings.flatten.length = 32 * p.siblings.length ∧
    p.siblings.flatten.length ≤ 4096 := by
  have := p.depth
  rw [byteCount p.siblings p.width]
  omega

/-- After consuming k siblings from the front, original level j is
still in slot j. No remaining sibling moves or wraps around the ring. -/
theorem sibling_slot {j k depth capacity : Nat} (live : k ≤ j)
    (level : j < depth) (fits : depth ≤ capacity) :
    Deque.index k (j - k) capacity = j ∧
    (depth - k) - 1 - (j - k) = depth - 1 - j := by
  unfold Deque.index
  split <;> omega

theorem fold_eq (xs : List Bytes) (width : ∀ h ∈ xs, h.length = 32) (node : Bytes) :
    Host.merkleRoot Hash.sha256 xs.flatten node = xs.foldl parent node := by
  unfold Host.merkleRoot
  rw [byteCount xs width, Nat.mul_div_cancel_left _ (by decide : 0 < 32)]
  induction xs generalizing node with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at width
    have take : (x ++ xs.flatten).take 32 = x := by rw [← width.1, List.take_left]
    have drop : (x ++ xs.flatten).drop 32 = xs.flatten := by rw [← width.1, List.drop_left]
    simp only [List.length_cons, List.range_succ_eq_map, List.foldl_cons,
      List.flatten_cons, take, drop, List.foldl_map]
    exact ih width.2 (parent node x)

/-- Splitting at any ancestor reconstructs the same root as host
authentication when the intermediate hash is passed to the next fold. -/
theorem split_at (p : TxGet.AuthenticatedPath) (k : Nat) (node : Bytes) :
    (p.siblings.drop k).foldl parent ((p.siblings.take k).foldl parent node) =
    Host.merkleRoot Hash.sha256 p.siblings.flatten node := by
  rw [← List.foldl_append, List.take_append_drop, fold_eq _ p.width]

private def path : TxGet.AuthenticatedPath :=
  ⟨Vector.replicate 32 2, [List.replicate 32 1, List.replicate 32 255], by simp, by decide⟩

private def context (p : TxGet.AuthenticatedPath) : TxGet.Context :=
  let input : Host.Input := ⟨Vector.replicate 32 0, 0, ⟨1000, []⟩, 0xffffffff⟩
  ⟨⟨2, 0, [input,input], []⟩, ⟨1, by decide⟩, false,
    fun i => if i.val = 0 then some p else none⟩

private def empty : Bank := ⟨⟨32, 128, false⟩, []⟩

private def scratch : Bank := ⟨⟨32, 256, false⟩, List.replicate 256 (List.replicate 32 0)⟩
private def noSiblings : TxGet.AuthenticatedPath := ⟨path.leaf, [], by simp, by decide⟩

private def load (p : TxGet.AuthenticatedPath) (ticks : Nat) (b : Bank := empty)
    (input : Nat := 0) : Option State := do
  let (_, s) ← loadPath (context p) 0 input {banks := [b], remaining := ticks}
  return s

#guard TxGet.read (context path) (.inputLeafHash 0) == some (List.replicate 32 2, 5)
#guard (load path 9).map (fun s => (s.banks[0]?.map Bank.values, s.remaining)) ==
  some (some path.siblings, 0)
#guard (load path 8).isNone
#guard (load path 9 empty 1).isNone
#guard (load path 9 empty 2).isNone
#guard (load path 9 scratch).bind (fun s => s.banks[0]?) ==
  some {scratch with values := path.siblings}
#guard (load noSiblings 1 {empty with values := path.siblings}).bind (fun s => s.banks[0]?) ==
  some empty
#guard (load noSiblings 1 ⟨⟨32, 127, false⟩, []⟩).isNone
#guard (load path 9 ⟨⟨32, 128, true⟩, []⟩).isNone
#guard (load path 9 ⟨⟨16, 128, false⟩, []⟩).isNone
#guard (load ⟨path.leaf, List.replicate 128 (List.replicate 32 0), by simp, by simp⟩ 513).isSome

private def split (ticks k : Nat) (replacement : Option Bytes := none) :
    Option (Bytes × Nat × Nat) := do
  let s ← load path ticks
  let (_, t) ← tapBranch 0 path.leaf.toArray.toList 0 k s
  let (n, _) ← bankCount 0 t
  let (_, u) ← tapBranch 0 (replacement.getD (t.registers 0)) 0 n t
  return (u.registers 0, n, u.remaining)

private def root := VM.bigEndian 0xec8334cc23395f82c5bfabdc4d439911a67d923420c6d0478e954a8075e393c0 32
#guard split 23 0 == some (root, 2, 0)
#guard split 23 1 == some (root, 1, 0)
#guard split 23 2 == some (root, 0, 0)
#guard split 23 1 (some (List.replicate 32 4)) ==
  some (VM.bigEndian 0xe7f516633d9714c473b2ff0d0b2d48df9fe5570059130f4c8c9b82c9654cd636 32, 1, 0)
#guard split 22 1 == none
#guard split 100 3 == none
#guard split 100 1 (some []) == none

end RegScript.Extensions.TapPath
