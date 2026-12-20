import RegScript.CSource.Hash.Algorithms
import RegScript.CSource.Value.WriteProgram

namespace RegScript.CSource.HashExec.PathRounds
open VM

def address (width : Nat) (index : UInt64) : Bytes :=
  (BaseValue.uintLoop WordWrite.addressShift.val.toUInt64 width index).2

theorem address_eq (width : Nat) (index : UInt64) :
    address width index = bigEndian index.toNat width := by
  rw [address, WordWrite.byte_step, (BaseValue.uintLoop_eq width index).2]

/-- Relate the actual stores in the eight-byte scratch array to the
word model used for PATH. The caller supplies the address bound. -/
theorem stored_address (width : Nat) (index : UInt64) (fits : width ≤ 8) :
    WordStore.pathBytes width index = some (address width index) := by
  rw [WordStore.pathBytes_eq width index fits,address_eq]

private def inputs (right : Bool) (pre height addr node sibling : Bytes) :=
  let child := fun choice => if right == choice then sibling else node
  [pre,height,addr,child HashPath.rules.loop.siblingLeft,child HashPath.rules.loop.siblingRight].take
    HashPath.rules.loop.count

theorem inputs_eq (right : Bool) (pre height addr node sibling : Bytes) :
    inputs right pre height addr node sibling =
      [pre,height,addr,if right then sibling else node,if right then node else sibling] := by
  rw [inputs, HashPath.rounds]
  cases right <;> rfl

private def parent (ctx : Context) (pre : Bytes) (width n level : Nat)
    (index : UInt64) (node sibling : Bytes) : Option Bytes := do
  let right := (index &&& 1) != 0
  let loop := HashPath.rules.loop
  let height := List.replicate (width-loop.fromEnd) HashPath.rules.initial ++ [(level+loop.start).toUInt8]
  let addr ← WordStore.pathBytes width (index >>> loop.shift.toUInt64)
  digestN ctx (inputs right pre height addr node sibling) n

private theorem parent_eq (ctx : Context) (pre : Bytes) (width n level : Nat)
    (index : UInt64) (node sibling : Bytes) (widthOK : 1 ≤ width ∧ width ≤ 8) (bound : level+1 ≤ 127) :
    parent ctx pre width n level index node sibling =
      hashN ctx n (pre ++ bigEndian (level+1) width ++ bigEndian (index.toNat/2) width ++
        (if index.toNat % 2 == 0 then node ++ sibling else sibling ++ node)) := by
  have cast : (level+1).toUInt8.toNat = level+1 := Nat.mod_eq_of_lt (by omega)
  have height := VM.CCrypto.chain_counter (level+1).toUInt8 (width-1)
  rw [cast, Nat.sub_add_cancel widthOK.1] at height
  have shift : (index >>> 1).toNat = index.toNat/2 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have parity : (index &&& 1 = 0) ↔ index.toNat % 2 = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and]; simp
  by_cases even : index.toNat % 2 = 0 <;>
    simp [parent, inputs_eq, HashPath.rounds, HashPath.first.1, digestN_eq, height, stored_address _ _ widthOK.2, address_eq,
      shift, parity, even, List.append_assoc]

/-- Siblings are slices of the bulk read. At the first round offset is zero,
and advancing one round moves the pointer by exactly one node width. -/
private def walk (ctx : Context) (pre siblings : Bytes) (width n : Nat) :
    Nat → Nat → UInt64 → Nat → Bytes → Option Bytes
  | 0, _, _, _, node => some node
  | k+1, level, index, offset, node => do
    let sibling := (siblings.drop offset).take n
    let next ← parent ctx pre width n level index node sibling
    walk ctx pre siblings width n k (level+1) (index >>> 1) (offset+n) next

def run (ctx : Context) (pre : Bytes) (width n level index depth : Nat)
    (siblings node : Bytes) : Option Bytes :=
  walk ctx pre siblings width n depth level index.toUInt64 0 node

private theorem walk_eq (ctx : Context) (pre siblings : Bytes) (width n depth level offset : Nat)
    (index : UInt64) (node : Bytes) (st : Machine)
    (input : (siblings.drop offset).take (depth*n) = st.stream.take (depth*n))
    (fit : depth*n ≤ st.stream.length) (size : n ≤ 520) (bound : level+depth ≤ 127)
    (widthOK : 1 ≤ width ∧ width ≤ 8) :
    pathLevels ctx pre width n level index.toNat depth node st =
      (walk ctx pre siblings width n depth level index offset node).map
        (fun root => (root,{st with stream := st.stream.drop (depth*n)})) := by
  induction depth generalizing level offset index node st with
  | zero => simp [pathLevels, walk]
  | succ d ih =>
    rw [Nat.succ_mul] at input fit
    have first : (siblings.drop offset).take n = st.stream.take n := by
      simpa [List.take_take, Nat.min_eq_left (by omega : n ≤ d*n+n)] using
        congrArg (List.take n) input
    have rest : (siblings.drop (offset+n)).take (d*n) = (st.stream.drop n).take (d*n) := by
      simpa [List.drop_take, List.drop_drop, Nat.add_comm n offset] using congrArg (List.drop n) input
    have shift : (index >>> 1).toNat = index.toNat/2 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    simp only [pathLevels, Machine.read, if_pos (And.intro size (by omega : n ≤ st.stream.length)),
      bind, Option.bind_some, walk, first]
    rw [parent_eq ctx pre width n level index node (st.stream.take n) widthOK (by omega)]
    generalize hashN ctx n _ = digest
    cases digest with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      have step := ih (level+1) (offset+n) (index >>> 1) v {st with stream := st.stream.drop n}
        rest (by simp; omega) (by omega)
      simpa [shift, List.drop_drop, Nat.succ_mul, Nat.add_comm (d*n) n] using step

/-- The bulk C read and the VM's individual reads deliver the same sibling
at every height, including calls where the selected digest fails. -/
theorem levels_eq (ctx : Context) (pre : Bytes) (width n level index depth : Nat)
    (node : Bytes) (st : Machine) (fit : depth*n ≤ st.stream.length) (size : n ≤ 520)
    (levelBound : level+depth ≤ 127) (widthOK : 1 ≤ width ∧ width ≤ 8)
    (indexOK : index < 256^width) :
    pathLevels ctx pre width n level index depth node st =
      (run ctx pre width n level index depth (st.stream.take (depth*n)) node).map
        (fun root => (root,{st with stream := st.stream.drop (depth*n)})) := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 256) widthOK.2
  have cast : index.toUInt64.toNat = index := Nat.mod_eq_of_lt (by change index < 256^8; omega)
  simpa [run, cast] using walk_eq ctx pre (st.stream.take (depth*n)) width n depth level 0
    index.toUInt64 node st (by simp [List.take_take]) fit size levelBound widthOK

theorem levels_short (ctx : Context) (pre : Bytes) (width n level index depth : Nat)
    (node : Bytes) (st : Machine) (small : st.stream.length < depth*n) :
    pathLevels ctx pre width n level index depth node st = none := by
  cases result : pathLevels ctx pre width n level index depth node st with
  | none => rfl
  | some pair =>
    obtain ⟨root, final⟩ := pair
    have consumed := pathLevels_stream_length result
    omega

end RegScript.CSource.HashExec.PathRounds
