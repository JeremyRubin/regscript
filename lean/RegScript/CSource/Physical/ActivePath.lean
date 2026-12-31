import RegScript.CSource.Physical.ActiveBank
import RegScript.CSource.Physical.Lowering

namespace RegScript.CSource.Physical.ActiveBank
open VM DeclaredBanks BankStorage Extensions
open ReleaseMachine (Op)

variable {ctx : Invocation}

private theorem debit_view (s : Machine ctx) (n : Nat) :
    ReleaseMachine.debit n (view s) =
      (s.balance.pay n).map (fun b => ((),view {s with balance := b})) := by
  have ok := (debit (ctx := ctx) n).correct s
  rw [← ok]
  simp only [debit,Option.map_map]
  rfl

private def pathCopy (id : Nat) (p : TxGet.AuthenticatedPath) : Op Unit := do
  let b ← ReleaseMachine.bank id
  guard (TapPath.fixed32 b ∧ 128 ≤ b.shape.capacity)
  ReleaseMachine.debit (units (32 * p.siblings.length))
  ReleaseMachine.setBank id {b with values := p.siblings}

private def copyStep (id : Nat) (p : TxGet.AuthenticatedPath) : Action ctx (pathCopy id p) where
  run s := match found : s.table.banks[id]? with
    | none => none
    | some d =>
      if shape : d.shape.isVariable = false ∧ d.shape.width = 32 ∧ 128 ≤ d.shape.capacity then do
        let paid ← s.balance.pay (units p.siblings.flatten.length)
        let t := {s with balance := paid}
        return ((),publish t found (load t d p shape.1 shape.2.1 shape.2.2))
      else none
  correct s := by
    dsimp only
    split
    · rename_i miss
      simp [pathCopy,ReleaseMachine.bank,StateT.bind,bind,bank_view,miss]
    · rename_i d found
      have test : (TapPath.fixed32 (d.view s.table.arena) ∧
          128 ≤ (d.view s.table.arena).shape.capacity) ↔
          d.shape.isVariable = false ∧ d.shape.width = 32 ∧ 128 ≤ d.shape.capacity := by
        simp [TapPath.fixed32,Descriptor.view,and_assoc]
      split
      · rename_i shape
        simp only [pathCopy,ReleaseMachine.bank,StateT.bind,bind,bank_view,found,Option.map_some,
          pure,Option.bind_some,guard,if_pos (test.mpr shape),StateT.pure,debit_view,
          (TapPath.copy_bound p).1]
        cases h : s.balance.pay (units (32 * p.siblings.length)) with
        | none => rfl
        | some paid =>
          simp only [Option.map_some,Option.bind_some,publish_view]
          rfl
      · rename_i shape
        simp [pathCopy,ReleaseMachine.bank,StateT.bind,bind,bank_view,found,guard,
          test,shape,failure]
        rfl

def loadPath (tx : TxGet.Context) (id input : Nat) :
    Action ctx (TapPath.loadPath tx id input) := by
  unfold TapPath.loadPath
  apply bindAction (liftAction _); intro p
  exact copyStep id p

private def siblings (d : Descriptor) (m : Arena) (depth : Nat) : List Bytes :=
  List.ofFn fun i : Fin depth =>
    readValue d.shape (project m d.offset d.shape.stride (BankSource.walk d.first d.shape.capacity i.val))

private theorem siblings_eq (s : Machine ctx) {id : Nat} {d : Descriptor}
    (found : s.table.banks[id]? = some d) {depth : Nat} (live : depth ≤ d.count) :
    siblings d s.table.arena depth = (d.view s.table.arena).values.take depth := by
  have valid := (s.valid.1 d (List.mem_iff_getElem?.mpr ⟨id,found⟩)).1
  have start : d.first < d.shape.capacity := valid.1
  have room : d.count ≤ d.shape.capacity := valid.2.1
  apply List.ext_getElem
  · simp [siblings,Descriptor.view,Descriptor.ring,Descriptor.resident,Resident.view,Nat.min_eq_left live]
  · intro i hi _
    have small : i < depth := by simpa [siblings] using hi
    simp only [siblings,List.getElem_ofFn,Descriptor.view,List.getElem_take,get_view,
      Ring.atForward,Descriptor.ring,Descriptor.resident,Resident.view,
      BankSource.walk_eq start (show i ≤ d.shape.capacity by omega)]

private def foldSpec (node : Bytes) (id depth : Nat) : Op Bytes := do
  let b ← ReleaseMachine.bank id
  guard (TapPath.fixed32 b ∧ node.length = 32 ∧ depth ≤ 128 ∧ depth ≤ b.values.length)
  ReleaseMachine.debit (RegScript.Compute.path 128 depth 0)
  let xs := b.values.take depth
  guard (xs.all fun h => h.length == 32)
  ReleaseMachine.hashCount depth (RegScript.Compute.blocks 128 * depth)
  ReleaseMachine.setBank id {b with values := b.values.drop depth}
  return xs.foldl TapPath.parent node

private def walkPath (node : Bytes) (id depth : Nat) : Action ctx (foldSpec node id depth) where
  run s := match found : s.table.banks[id]? with
    | none => none
    | some d =>
      if ok : (!d.shape.isVariable && d.shape.width == 32) ∧ node.length = 32 ∧
            depth ≤ 128 ∧ depth ≤ d.count then do
        let paid ← s.balance.pay (RegScript.Compute.path 128 depth 0)
        let root := (siblings d s.table.arena depth).foldl TapPath.parent node
        let t := {s with
          balance := paid
          hashCalls := s.hashCalls.add depth
          hashBlocks := s.hashBlocks.add (3 * depth)}
        return (root,publish t found (keep t found depth 0 ok.2.2.2))
      else none
  correct s := by
    dsimp only
    split
    · rename_i miss
      simp [foldSpec,ReleaseMachine.bank,StateT.bind,bind,bank_view,miss]
    · rename_i d found
      have size : (d.view s.table.arena).values.length = d.count := by
        simp [Descriptor.view,Descriptor.ring,Descriptor.resident,Resident.view]
      have fixed : TapPath.fixed32 (d.view s.table.arena) =
          (!d.shape.isVariable && d.shape.width == 32) := rfl
      simp only [foldSpec,ReleaseMachine.bank,StateT.bind,bind,bank_view,found,
        Option.map_some,pure,Option.bind_some,size,guard,fixed]
      split
      · rename_i ok
        have width : ((d.view s.table.arena).values.take depth).all (fun h => h.length == 32) := by
          apply List.all_eq_true.mpr
          intro h mem
          have sane := (s.valid.1 d (List.mem_iff_getElem?.mpr ⟨id,found⟩)).2 h
            (List.mem_of_mem_take mem)
          have fixed := ok.1
          simp at fixed
          simp [Shape.accepts,fixed] at sane
          simp [sane]
        have take : ((d.view s.table.arena).values.drop depth).take (d.count-depth-0) =
            (d.view s.table.arena).values.drop depth := by
          apply List.take_of_length_le
          simp [size]
        simp only [StateT.pure,pure,debit_view,Option.bind_some,if_pos width]
        cases h : s.balance.pay (RegScript.Compute.path 128 depth 0) with
        | none => rfl
        | some paid =>
          simp only [Option.map_some,Option.bind_some,publish_view,take,siblings_eq s found ok.2.2.2]
          rfl
      · rfl

def tapBranch (dst : Register) (node : Bytes) (id depth : Nat) :
    Action ctx (TapPath.tapBranch dst node id depth) := by
  have agree : TapPath.tapBranch dst node id depth =
      (foldSpec node id depth >>= ReleaseMachine.write dst.val) := by
    simp only [TapPath.tapBranch,foldSpec,ReleaseMachine.hashCount,bind_assoc,pure_bind]
  rw [agree]
  exact bindAction (walkPath node id depth) (write dst.val)

end RegScript.CSource.Physical.ActiveBank
