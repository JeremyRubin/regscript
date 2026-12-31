import RegScript.Nano.Transaction.Select
import RegScript.Extensions.TxGet

namespace RegScript.NanoBase.TransactionFields
open CandidateProbe

/-- Read a field from the transaction frame. Offsets and widths depend
only on script lengths and the numbers of inputs and outputs. -/
private def readField (f : Frame (total s*8)) (k : Key s) : Vector UInt8 (width s k) :=
  Vector.ofFn fun i => octet f (pin s k i)

private theorem field_eq (tx : Host.Tx) (idx : UInt32) (k : Key (shape tx)) :
    (readField (encode tx idx) k).toList = data tx idx k := by
  apply List.ext_getElem
  · simp [field_width]
  intro i hx hy
  have lt : i < width (shape tx) k := by simpa using hx
  simp only [readField, Vector.getElem_toList, Vector.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (octet_at _ _ ⟨j,hj⟩).trans (pin_eq tx idx k ⟨i,lt⟩ ⟨j,hj⟩)

private def readWord (f : Frame (total s*8)) (k : Key s) : BitVec (width s k*8) :=
  bits (fun j => f (wordPin s k j))

private theorem readWord_eq (tx : Host.Tx) (idx : UInt32) (k : Key (shape tx))
    (v : BitVec (width (shape tx) k*8))
    (serialized : data tx idx k = Host.le (width (shape tx) k) v.toNat) :
    readWord (encode tx idx) k = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bits_at _ ⟨j,hj⟩).trans (word_bit tx idx k v.toNat serialized ⟨j,hj⟩)

def selected (s : Shape) (f : Frame (total s*8)) : UInt32 := ⟨readWord f .selected⟩

theorem selected_eq (tx : Host.Tx) (idx : UInt32) : selected (shape tx) (encode tx idx) = idx :=
  UInt32.toBitVec_inj.mp (readWord_eq tx idx .selected idx.toBitVec rfl)

private def readInput (f : Frame (total s*8)) (i : Fin s.inputs.length) : Host.Input :=
  ⟨readField f (.prevHash i), ⟨readWord f (.prevIndex i)⟩,
   ⟨⟨readWord f (.spentAmount i)⟩, (readField f (.spentScript i)).toList⟩, ⟨readWord f (.sequence i)⟩⟩

private def readOutput (f : Frame (total s*8)) (i : Fin s.outputs.length) : Host.Output :=
  ⟨⟨readWord f (.amount i)⟩, (readField f (.script i)).toList⟩

def transaction (s : Shape) (f : Frame (total s*8)) : Host.Tx :=
  ⟨⟨readWord f .version⟩, ⟨readWord f .lockTime⟩, List.ofFn (readInput f), List.ofFn (readOutput f)⟩

theorem transaction_eq (tx : Host.Tx) (idx : UInt32) : transaction (shape tx) (encode tx idx) = tx := by
  have ins : List.ofFn (readInput (encode tx idx)) = tx.inputs := by
    apply List.ext_getElem
    · simp [shape]
    intro i hx hy
    rw [List.getElem_ofFn]
    let j : Fin (shape tx).inputs.length := ⟨i,by simpa [shape] using hy⟩
    have hash : readField (encode tx idx) (.prevHash j) = tx.inputs[i].txid := by
      apply Vector.toList_inj.mp
      exact field_eq tx idx (.prevHash j)
    rw [readInput, hash, readWord_eq tx idx (.prevIndex j) tx.inputs[i].index.toBitVec rfl,
      readWord_eq tx idx (.spentAmount j) tx.inputs[i].spent.amount.toBitVec rfl, field_eq,
      readWord_eq tx idx (.sequence j) tx.inputs[i].sequence.toBitVec rfl]
    rfl
  have outs : List.ofFn (readOutput (encode tx idx)) = tx.outputs := by
    apply List.ext_getElem
    · simp [shape]
    intro i hx hy
    rw [List.getElem_ofFn]
    let j : Fin (shape tx).outputs.length := ⟨i,by simpa [shape] using hy⟩
    rw [readOutput, readWord_eq tx idx (.amount j) tx.outputs[i].amount.toBitVec rfl, field_eq]
    rfl
  rw [transaction, readWord_eq tx idx .version tx.version.toBitVec rfl,
    readWord_eq tx idx .lockTime tx.lockTime.toBitVec rfl, ins, outs]

end RegScript.NanoBase.TransactionFields

namespace RegScript.NanoBase.RawSpend.Active
open CandidateProbe Extensions.TxGet

def wordBits (v : BitVec n) : Frame n := fun j => v.getLsbD j.val

theorem wordBits_eq (v : BitVec n) : bits (wordBits v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  exact fun _ h => bits_at _ ⟨_,h⟩

def byteBits (n : Nat) (xs : Bytes) : Frame (n*8) :=
  let bytes := xs.toArray
  Compile.pack fun i => wordBits (bytes[i.val]?.getD 0).toBitVec

def readBytes (f : Frame (n*8)) : Vector UInt8 n :=
  Vector.ofFn fun i => ⟨bits (Compile.view f i)⟩

theorem readBytes_eq (xs : Bytes) (len : xs.length = n) :
    (readBytes (byteBits n xs)).toList = xs := by
  subst n
  apply List.ext_getElem
  · simp
  intro i hx hy
  simp [readBytes, byteBits, Compile.view_pack, wordBits_eq]

/-- One public path slot per input. The slot reserves all 128 possible
sibling rows, but only the depth selected on the frame is read. -/
structure PathPins where
  available : Bool
  depth : Frame 8
  leaf : Frame (32*8)
  siblings : Fin 128 → Frame (32*8)

def PathPins.encode : Option AuthenticatedPath → PathPins
  | none => ⟨false, fun _ => false, fun _ => false, fun _ _ => false⟩
  | some p => ⟨true, wordBits p.siblings.length.toUInt8.toBitVec, byteBits 32 p.leaf.toList,
      fun j => byteBits 32 (p.siblings[j.val]?.getD [])⟩

private def PathPins.readAt (p : PathPins) (depth : Nat) : Option AuthenticatedPath :=
  if h : p.available ∧ depth ≤ 128 then
    let siblings := List.ofFn fun j : Fin depth =>
      (readBytes (p.siblings ⟨j.val, Nat.lt_of_lt_of_le j.isLt h.2⟩)).toList
    some ⟨readBytes p.leaf, siblings, by
      intro b hb
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      simp, by simpa [siblings] using h.2⟩
  else none

def PathPins.read (p : PathPins) : Option AuthenticatedPath :=
  p.readAt (bits p.depth).toNat

private theorem path_eq {p q : AuthenticatedPath}
    (leaf : p.leaf.toList = q.leaf.toList) (siblings : p.siblings = q.siblings) : p = q := by
  replace leaf := Vector.toList_inj.mp leaf
  cases p; cases q
  simp_all

theorem PathPins.read_eq (p : Option AuthenticatedPath) : (encode p).read = p := by
  cases p with
  | none => simp [read, readAt, encode]
  | some p =>
    have depth := p.depth
    have depthEq : (bits (wordBits p.siblings.length.toUInt8.toBitVec)).toNat = p.siblings.length := by
      rw [wordBits_eq]
      exact Nat.mod_eq_of_lt (by change p.siblings.length < 256; omega)
    simp only [read, encode, depthEq]
    simp only [readAt, depth, and_true, dite_true, Option.some.injEq]
    apply path_eq
    · exact readBytes_eq _ (by simp)
    · apply List.ext_getElem
      · simp
      intro i hx hy
      rw [List.getElem_ofFn]
      simp only [List.getElem?_eq_getElem hy, Option.getD_some]
      exact readBytes_eq _ (p.width _ (List.getElem_mem hy))

end RegScript.NanoBase.RawSpend.Active
