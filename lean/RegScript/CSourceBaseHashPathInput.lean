import RegScript.CSourceBaseHashChain
import RegScript.CSourcePolicyExecLiteral

namespace RegScript.CSource.HashExec.PathInput
open VM MixedExec

private def costLines (width : Nat) := [
  "static size_t path_work(size_t logical_blocks, unsigned int depth, unsigned int leaf) {",
  "    return 1 + units(2 + depth, " ++ toString width ++ ") + logical_blocks + depth + leaf;",
  "}"]

private def costWidth : {n : Nat // cHandlerLines! "hash.c" "path_work" = costLines n} :=
  ⟨8, by decide +kernel⟩

private def blocksLines (parentFirst : Bool) := [
  "static size_t path_blocks(size_t preimage, unsigned int size, unsigned int depth, unsigned int leaf) {",
  "    return depth * blocks(" ++ (if parentFirst then "preimage" else "preimage - size") ++
    ") + leaf * blocks(preimage - size);",
  "}"]

private def blockBody : {parentFirst : Bool // cHandlerLines! "hash.c" "path_blocks" = blocksLines parentFirst} :=
  ⟨true, by decide +kernel⟩

def depth (m : UInt8) := m.toNat &&& 127
def leaf (m : UInt8) := m.toNat >>> 7

theorem mode_eq (m : UInt8) : depth m = m.toNat % 128 ∧ leaf m = (if 128 ≤ m.toNat then 1 else 0) := by
  have t : ∀ i : Fin 256, depth i.val.toUInt8 = i.val % 128 ∧
      leaf i.val.toUInt8 = (if 128 ≤ i.val then 1 else 0) := by decide +kernel
  simpa using t ⟨m.toNat, m.toNat_lt⟩

abbrev indexFits (i : UInt64) (width : Nat) := i ≤ (0xffffffffffffffff : UInt64) >>> (8 * (8-width)).toUInt64

theorem indexFits_eq (i : UInt64) (width : Nat) (bounds : 1 ≤ width ∧ width ≤ 8) :
    indexFits i width ↔ i.toNat < 256^width := by
  have t : ∀ w : Fin 9, 1 ≤ w.val →
      ((0xffffffffffffffff : UInt64) >>> (8 * (8-w.val)).toUInt64).toNat + 1 = 256^w.val := by decide +kernel
  have bound := t ⟨width, by omega⟩ bounds.1
  change ((0xffffffffffffffff : UInt64) >>> (8*(8-width)).toUInt64).toNat + 1 = 256^width at bound
  unfold indexFits
  rw [UInt64.le_iff_toNat_le]
  omega

def cost (abi : Charge.SizeABI) (parent n levels withLeaf : Nat) :=
  let logical := levels * Digest.blocks abi (if blockBody.val then parent else parent-n) +
    withLeaf * Digest.blocks abi (parent-n)
  1 + Charge.spanUnits abi (2+levels) costWidth.val + logical + levels + withLeaf

theorem cost_eq (abi : Charge.SizeABI) (parent n d : Nat) (f : Bool)
    (bound : parent ≤ 1024) (depth : d ≤ 127) : cost abi parent n d (if f then 1 else 0) =
    1 + units (2+d) + d * (blocks parent + units 5) +
      (if f then blocks (parent-n) + units 4 else 0) := by
  rw [cost, show blockBody.val = true from rfl, if_pos rfl,
    show costWidth.val = 8 from rfl, Charge.spanUnits_eq abi (2+d) (by omega),
    Digest.blocks_eq abi parent bound, Digest.blocks_eq abi (parent-n) (by omega)]
  cases f <;> simp [blocks, units, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def node (e : Env σ) (s : State σ) (ord : Option UInt8) (selector : UInt8) (n : Nat) :
    Option (Operand.Borrow × Reader) := do
  if selector == 255 then
    let (ok,r,out) := Reader.take n s.stream (some ⟨none,0⟩)
    guard ok
    let span ← out
    return (.array e.witness (span.data.getD 0) span.len, r)
  else
    let v ← Operand.source e.fetch e.layout s.cells.memory ord selector
    return (v,s.stream)

def selectNode (vm : Machine) (ord : Option Nat) (sel : UInt8) (n : Nat) : Option (Bytes × Bytes) :=
  if sel == 255 then
    if n ≤ vm.stream.length then some (vm.stream.take n, vm.stream.drop n) else none
  else (vm.source ord sel).map fun v => (v,vm.stream)

theorem node_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (sel : UInt8) (n : Nat)
    {max budget : Nat} (good : Valid e s max budget) :
    Option.Rel (fun (pair : Operand.Borrow × Reader) (vals : Bytes × Bytes) =>
      pair.1.valid s.cells.memory ∧ pair.1.bytes s.cells.memory = vals.1 ∧
      pair.2.Live e.witness max ∧ pair.2.unread e.witness = vals.2)
      (node e s ord sel n) (selectNode (view e s) (ord.map UInt8.toNat) sel n) := by
  obtain ⟨_, stream, ⟨free, owns⟩, resident, _, _⟩ := good
  by_cases direct : sel = 255
  · subst sel
    by_cases room : n ≤ s.stream.len - s.stream.pos
    · have bound := stream.backing
      have cur := stream.cursor
      have input : (s.stream.data.map (· + s.stream.pos)).getD 0 + n ≤ e.witness.length := by
        cases ptr : s.stream.data with
        | none => have z := stream.nullEmpty ptr; simp; omega
        | some base => simp [ptr] at bound ⊢; omega
      have suffix := Reader.unread_skip s.stream n e.witness
      simp only [node, selectNode, beq_self_eq_true, ↓reduceIte, Reader.take_eq, room, guard, pure, bind,
        Option.map_some, Option.bind_some]
      change Option.Rel _ _ (if n ≤ (s.stream.unread e.witness).length then _ else _)
      rw [Reader.unread_length stream, if_pos room]
      exact .some ⟨input, Reader.borrowed_bytes stream room, Reader.skip_live stream room, suffix⟩
    · simp only [node, selectNode, beq_self_eq_true, ↓reduceIte, Reader.take_eq, room, guard,
        bind, Bool.false_eq_true, failure, Option.bind_none]
      change Option.Rel _ none (if n ≤ (s.stream.unread e.witness).length then _ else _)
      rw [Reader.unread_length stream, if_neg room]
      exact .none
  · have rel := Operand.source_eq e.fetch e.d e.sized e.layout s.cells free owns resident
      {s.base with stream := s.stream.unread e.witness, work := s.work.remaining.toNat, site := s.cache.site.toNat} ord sel
    change Option.Rel _ _ ((view e s).source _ _) at rel
    simp [node, selectNode, direct]
    cases c : Operand.source e.fetch e.layout s.cells.memory ord sel <;> rw [c] at rel
    all_goals cases l : (view e s).source (ord.map UInt8.toNat) sel <;> rw [l] at rel
    all_goals first | cases rel | exact .none
    · exact .none
    · exact .some ⟨‹_ ∧ _›.1, ‹_ ∧ _›.2, stream, rfl⟩

end RegScript.CSource.HashExec.PathInput
