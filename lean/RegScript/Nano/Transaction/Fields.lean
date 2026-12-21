import RegScript.Nano.Circuit.InputFields
import RegScript.Nano.Circuit.Compile
import RegScript.Nano.Admission.CandidateProbe
import RegScript.Transaction

namespace RegScript.NanoBase.TransactionFields
open ShaMessage CandidateProbe

/-- A shape contains only the input/output script lengths. All amounts,
outpoints, script bytes, sequences and the selected input remain wires. -/
structure Shape where
  inputs : List Nat
  outputs : List Nat
deriving DecidableEq, Repr

def shape (tx : Host.Tx) : Shape := ⟨tx.inputs.map (·.spent.script.length),tx.outputs.map (·.script.length)⟩

inductive Key (s : Shape) where
  | version | lockTime | selected
  | prevHash (i : Fin s.inputs.length)
  | prevIndex (i : Fin s.inputs.length)
  | spentAmount (i : Fin s.inputs.length)
  | spentScript (i : Fin s.inputs.length)
  | sequence (i : Fin s.inputs.length)
  | amount (i : Fin s.outputs.length)
  | script (i : Fin s.outputs.length)
deriving DecidableEq

def inputRows (s : Shape) (i : Fin s.inputs.length) : List (Key s) :=
  [.prevHash i,.prevIndex i,.spentAmount i,.spentScript i,.sequence i]
def outputRows (s : Shape) (i : Fin s.outputs.length) : List (Key s) := [.amount i,.script i]
def schema (s : Shape) : List (Key s) := [.version,.lockTime,.selected] ++
  (List.finRange s.inputs.length).flatMap (inputRows s) ++ (List.finRange s.outputs.length).flatMap (outputRows s)

def width (s : Shape) : Key s → Nat
  | .version | .lockTime | .selected | .prevIndex _ | .sequence _ => 4
  | .prevHash _ => 32
  | .spentAmount _ | .amount _ => 8
  | .spentScript i => s.inputs[i]
  | .script i => s.outputs[i]

private theorem present (s : Shape) (k : Key s) : k ∈ schema s := by
  have ins (i : Fin s.inputs.length) (j : Key s) (in_ : j∈inputRows s i) :
      j ∈ (List.finRange s.inputs.length).flatMap (inputRows s) := List.mem_flatMap.mpr ⟨i,by simp,in_⟩
  have outs (i : Fin s.outputs.length) (j : Key s) (out : j∈outputRows s i) :
      j ∈ (List.finRange s.outputs.length).flatMap (outputRows s) := List.mem_flatMap.mpr ⟨i,by simp,out⟩
  cases k with
  | version | lockTime | selected => simp [schema]
  | prevHash i | prevIndex i | spentAmount i | spentScript i | sequence i =>
    apply List.mem_append_left; apply List.mem_append_right; exact ins i _ (by simp [inputRows])
  | amount i | script i => apply List.mem_append_right; exact outs i _ (by simp [outputRows])

def index (s : Shape) (k : Key s) : Fin (schema s).length :=
  ⟨(schema s).idxOf k,List.idxOf_lt_length_iff.mpr (present s k)⟩

theorem key_eq (s : Shape) (k : Key s) : (schema s)[(index s k).val]=k := by
  exact List.getElem_idxOf ..

def widths (s : Shape) (i : Fin (schema s).length) := width s (schema s)[i]
abbrev total (s : Shape) := InputFields.size (widths s)
def offset (s : Shape) (k : Key s) := ((List.ofFn (widths s)).take (index s k).val).sum

private theorem through (xs : List Nat) (i : Fin xs.length) : (xs.take i.val).sum+xs[i]≤xs.sum := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons n xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons]
      change n+(xs.take j.val).sum+xs[j]≤n+xs.sum
      have h := ih j; omega

theorem room (s : Shape) (k : Key s) : offset s k+width s k≤total s := by
  let ws := List.ofFn (widths s)
  let j : Fin ws.length := ⟨(index s k).val,by simp [ws]⟩
  have h := through ws j
  change ((List.ofFn (widths s)).take (index s k).val).sum+(List.ofFn (widths s))[j.val]≤_ at h
  simp only [List.getElem_ofFn] at h
  change offset s k + width s (schema s)[(index s k).val]≤total s at h
  rwa [key_eq] at h

def byteRow (s : Shape) (k : Key s) (i : Fin (width s k)) : Fin (total s) :=
  ⟨offset s k+i.val,by have := room s k; have := i.isLt; omega⟩

/-- Byte rows use wire order, with little-endian bits per byte. -/
def pin (s : Shape) (k : Key s) (i : Fin (width s k)) (j : Fin 8) := Compile.wire (byteRow s k i) j

def data (tx : Host.Tx) (idx : UInt32) : Key (shape tx) → Bytes
  | .version => Host.le 4 tx.version.toNat
  | .lockTime => Host.le 4 tx.lockTime.toNat
  | .selected => Host.le 4 idx.toNat
  | .prevHash i => (tx.inputs[i.val]'(by simpa [shape] using i.isLt)).txid.toArray.toList
  | .prevIndex i => Host.le 4 (tx.inputs[i.val]'(by simpa [shape] using i.isLt)).index.toNat
  | .spentAmount i => Host.le 8 (tx.inputs[i.val]'(by simpa [shape] using i.isLt)).spent.amount.toNat
  | .spentScript i => (tx.inputs[i.val]'(by simpa [shape] using i.isLt)).spent.script
  | .sequence i => Host.le 4 (tx.inputs[i.val]'(by simpa [shape] using i.isLt)).sequence.toNat
  | .amount i => Host.le 8 (tx.outputs[i.val]'(by simpa [shape] using i.isLt)).amount.toNat
  | .script i => (tx.outputs[i.val]'(by simpa [shape] using i.isLt)).script

theorem field_width (tx : Host.Tx) (idx : UInt32) (k : Key (shape tx)) :
    (data tx idx k).length=width (shape tx) k := by
  cases k <;> simp [data,width,shape,Host.le]
  case spentScript i =>
    change _=(tx.inputs.map (fun x => x.spent.script.length))[i.val]'(by simpa [shape] using i.isLt)
    rw [List.getElem_map]
  case script i =>
    change _=(tx.outputs.map (fun x => x.script.length))[i.val]'(by simpa [shape] using i.isLt)
    rw [List.getElem_map]

private def values (tx : Host.Tx) (idx : UInt32) (j : Fin (schema (shape tx)).length) :=
  data tx idx (schema (shape tx))[j]

private theorem sizes (tx : Host.Tx) (idx : UInt32) :
    (fun j => (values tx idx j).length)=widths (shape tx) := funext fun _ => field_width _ _ _

def bytes (tx : Host.Tx) (idx : UInt32) : Vector UInt8 (total (shape tx)) :=
  (InputFields.bytes (values tx idx)).cast (congrArg InputFields.size (sizes tx idx))

def encode (tx : Host.Tx) (idx : UInt32) : Frame (total (shape tx)*8) :=
  Compile.pack (fun r j => (bytes tx idx)[r].toBitVec.getLsbD j.val)

def expressions (s : Shape) (k : Key s) := InputFields.field (widths s) (index s k)

theorem expressions_eq (tx : Host.Tx) (idx : UInt32) (k : Key (shape tx)) :
    (expressions (shape tx) k).map (byte (assignment (bytes tx idx)))=data tx idx k := by
  let j := index (shape tx) k
  have e := InputFields.field_eq (values tx idx) j
  have parsed : values tx idx j = data tx idx k := congrArg (data tx idx) (key_eq _ k)
  rw [←parsed]
  have xs (w : Nat) (v : Vector UInt8 w) (m : Nat) (eq : w=m) : assignment (v.cast eq)=assignment v := by subst m; rfl
  erw [expressions,bytes,xs,←sizes]
  exact e

theorem pin_eq (tx : Host.Tx) (idx : UInt32) (k : Key (shape tx)) (i : Fin (width (shape tx) k)) (j : Fin 8) :
    encode tx idx (pin (shape tx) k i j) = ((data tx idx k)[i.val]'(by rw [field_width]; exact i.isLt)).toBitVec.getLsbD j.val := by
  let s := shape tx
  have field := expressions_eq tx idx k
  have actual := field
  simp only [expressions,InputFields.field,List.map_take,List.map_drop] at actual
  erw [bytes_eq] at actual
  have eqWidth : widths s (index s k)=width s k := congrArg (width s) (key_eq s k)
  change (((bytes tx idx).toList.drop (offset s k)).take (widths s (index s k)))=data tx idx k at actual
  rw [eqWidth] at actual
  have bound : i.val<(data tx idx k).length := by rw [field_width]; exact i.isLt
  have inside : i.val<(((bytes tx idx).toList.drop (offset s k)).take (width s k)).length := actual ▸ bound
  have row := List.getElem_of_eq actual inside
  simp only [List.getElem_take,List.getElem_drop] at row
  have b : (bytes tx idx)[byteRow s k i] = (data tx idx k)[i.val] := row
  exact (congrFun (congrFun (Compile.view_pack _) (byteRow s k i)) j).trans (congrArg (fun v : UInt8 => v.toBitVec.getLsbD j.val) b)

end RegScript.NanoBase.TransactionFields
