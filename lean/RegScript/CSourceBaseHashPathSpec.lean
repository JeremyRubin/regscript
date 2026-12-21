import RegScript.CSourceBaseHashPathReference

namespace RegScript.CSource.HashExec.PathBody
open VM

private def checkedNode (st : Machine) (ord : Option Nat) (sel : UInt8) (n : Nat) :
    Option (Bytes × Machine) := if sel == 0xff then st.read n else do
  let value ← st.source ord sel
  guard (value.length == n)
  pure (value,st)

/-- The dispatch charge changes only work. Both node sources supply the same
bytes and resulting stream before and after that debit. -/
private theorem checkedNode_eq (st : Machine) (ord : Option Nat) (sel : UInt8) (n work : Nat)
    (size : n ≤ 520) :
    checkedNode {st with work} ord sel n = (do
      let (bs,stream) ← PathInput.selectNode st ord sel n
      guard (bs.length == n)
      pure (bs,{st with stream,work})) := by
  by_cases direct : sel = 255
  · subst sel
    by_cases room : n ≤ st.stream.length <;>
      simp [checkedNode, Machine.read, PathInput.selectNode, guard, size, room, Nat.min_eq_left]
  · simp only [checkedNode, PathInput.selectNode, beq_iff_eq, direct, ↓reduceIte]
    change ((st.source ord sel).bind _) = _
    cases st.source ord sel <;> rfl

private theorem compute (ctx : Context) (pre : Bytes) (width n index d : Nat) (f : Bool)
    (node : Bytes) (st : Machine) (dst : Nat)
    (size : n ≤ 520) (bound : d ≤ 127) (widthOK : 1 ≤ width ∧ width ≤ 8)
    (indexOK : index < 256^width) :
    (do
      let initial ← leafHash ctx pre width n index f node
      let (root, final) ← pathLevels ctx pre width n 0 index d initial st
      final.write dst root) =
    if d*n ≤ st.stream.length then
      finishVM ctx {st with stream := st.stream.drop (d*n)} dst pre (st.stream.take (d*n))
        width n index d f node else none := by
  unfold finishVM
  cases leafHash ctx pre width n index f node with
  | none => split <;> rfl
  | some initial =>
    simp only [bind, Option.bind_some]
    split
    · rename_i room
      rw [PathRounds.levels_eq ctx pre width n 0 index d initial st room size (by omega) widthOK indexOK]
      cases PathRounds.run ctx pre width n 0 index d (st.stream.take (d*n)) initial <;> rfl
    · rename_i short
      rw [PathRounds.levels_short ctx pre width n 0 index d initial st (by omega)]
      rfl

private theorem checked (abi : Charge.SizeABI) (ctx : Context) (st : Machine) (ord : Option Nat)
    (dst : Nat) (pre : Bytes) (word : UInt64) (mode packed sel : UInt8) :
    (do
      let width := counterWidth packed
      let n := nodeSize packed
      let d := PathInput.depth mode
      let f := decide (128 ≤ mode.toNat)
      let parent := pre.length + 2*width + 2*n
      guard (word.toNat < 256^width ∧ parent ≤ 1024)
      let paid ← st.debit (1 + units (2+d) + d * (blocks parent + units 5) +
        (if f then blocks (parent-n) + units 4 else 0))
      let (bs,rest) ← checkedNode paid ord sel n
      let initial ← leafHash ctx pre width n word.toNat f bs
      let (root,final) ← pathLevels ctx pre width n 0 word.toNat d initial rest
      final.write dst root) = reference abi ctx st ord dst pre word mode packed sel := by
  let width := counterWidth packed
  let n := nodeSize packed
  let d := PathInput.depth mode
  let f := decide (128 ≤ mode.toNat)
  let parent := pre.length + 2*width + 2*n
  let cost := 1 + units (2+d) + d * (blocks parent + units 5) +
    (if f then blocks (parent-n) + units 4 else 0)
  have hmode := PathInput.mode_eq mode
  have depth : d ≤ 127 := by dsimp [d]; rw [hmode.1]; omega
  have w : 1 ≤ width ∧ width ≤ 8 := by dsimp [width]; rw [width_eq]; have := packed.toNat_lt; omega
  have size : n ≤ 520 := by dsimp [n]; rw [node_eq]; omega
  have indexGuard := PathInput.indexFits_eq word width w
  have flag : PathInput.leaf mode = (if f then 1 else 0) := by simpa [f] using hmode.2
  have leaf : (PathInput.leaf mode != 0) = f := by rw [flag]; cases f <;> rfl
  unfold reference
  dsimp only
  simp only [show counterWidth packed = width from rfl, show nodeSize packed = n from rfl,
    show PathInput.depth mode = d from rfl, show decide (128 ≤ mode.toNat) = f from rfl,
    show pre.length + 2*width + 2*n = parent from rfl,
    show 1 + units (2+d) + d * (blocks parent + units 5) +
      (if f then blocks (parent-n) + units 4 else 0) = cost from rfl]
  rw [leaf, show HashPath.rules.input.capacity = 1024 from rfl]
  simp only [guard, indexGuard, bind, pure, failure, Alternative.failure]
  by_cases fits : word.toNat < 256^width
  · simp only [fits, true_and, ↓reduceIte, Option.bind_some]
    cases got : PathInput.selectNode st ord sel n with
    | none =>
      by_cases cap : parent ≤ 1024 <;> by_cases paid : cost ≤ st.work <;>
        simp [cap, paid, Machine.debit, checkedNode_eq st ord sel n _ size, got]
    | some pair =>
      obtain ⟨bs,stream⟩ := pair
      simp only [Option.bind_some]
      by_cases cap : parent ≤ 1024
      · have hc : PathInput.cost abi parent n d (PathInput.leaf mode) = cost := by
          rw [flag, PathInput.cost_eq abi parent n d f cap depth]
        rw [hc]
        by_cases paid : cost ≤ st.work
        · simp only [cap, ↓reduceIte, Option.bind_some, Machine.debit, paid,
            checkedNode_eq st ord sel n _ size, got, bind, Option.bind_some]
          by_cases len : bs.length = n
          · simp only [guard, len, beq_self_eq_true, ↓reduceIte, pure, Option.bind_some]
            have finish := compute ctx pre width n word.toNat d f bs
              {st with stream, work := st.work-cost} dst size depth w fits
            by_cases room : d*n ≤ stream.length <;>
              simpa only [bind, room, ↓reduceIte, Option.bind_some, Option.bind_none] using finish
          · simp [guard,len,failure,Alternative.failure]
        · by_cases len : bs.length = n <;> by_cases room : d*n ≤ stream.length <;>
            simp [len,room,cap,Machine.debit,paid]
      · by_cases len : bs.length = n <;> by_cases room : d*n ≤ stream.length <;>
          simp [len,room,cap]
  · simp [fits]

theorem path_spec (abi : Charge.SizeABI) (ctx : Context) (st : Machine) (ord : Option Nat)
    (dst : Nat) (p i mode packed sel : UInt8) :
    path ctx ord dst p i mode packed sel st = (do
      let pre ← st.source ord p
      let encoded ← st.source ord i
      let index ← readInteger encoded
      reference abi ctx st ord dst pre index mode packed sel) := by
  unfold path
  simp only [bind]
  congr 1
  funext pre
  congr 1
  funext encoded
  have decoded := readInteger_eq encoded
  cases result : readInteger encoded with
  | none =>
    rw [result] at decoded
    by_cases h : encoded.length ≤ 8
    · simp [h] at decoded
    · simp [h, guard, failure, Alternative.failure]
  | some word =>
    rw [result] at decoded
    by_cases h : encoded.length ≤ 8
    · simp [h] at decoded
      have body := checked abi ctx st ord dst pre word mode packed sel
      rw [width_eq, node_eq, (PathInput.mode_eq mode).1, decoded] at body
      by_cases direct : sel = 255 <;> by_cases leaf : 128 ≤ mode.toNat <;>
        simpa [h, checkedNode, leafHash, and_assoc, direct, leaf, Option.bind_assoc] using body
    · simp [h] at decoded

end RegScript.CSource.HashExec.PathBody
