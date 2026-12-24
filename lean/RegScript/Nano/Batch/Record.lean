import RegScript.Nano.Batch.Wire
import RegScript.Nano.Raw.Token

namespace RegScript.NanoBase.BatchRecord
open ReleaseControl UlebSelect

/-- A zero sentinel supplies a total byte port. The reader independently
checks the length of each field against the remaining window. -/
abbrev raw (n : Nat) := (n+1)*8 + BatchWire.size

def data (d : Directory) (mode : Option Nat) (bs : Bytes) : Frame (raw bs.length) :=
  Product.pack (Compile.pack fun r i => (bs[r.val]?.getD 0).toBitVec.getLsbD i.val)
    (BatchWire.data d mode)

def byte (n : Nat) : BytePins (raw n) := fun j i =>
  (Product.left ((n+1)*8) _).pin (Compile.wire ⟨min j n,by omega⟩ i)

def ports (n pc : Nat) (l : Layout (raw n) m) : RawToken.Ports m where
  bytes j i := l.pin (byte n (pc+j) i)
  calls := BatchPolicy.ports (BatchWire.pins (l.inside (Product.right ((n+1)*8) _)))

theorem data_bytes (d : Directory) (mode : Option Nat) (bs : Bytes) :
    Encoded (byte bs.length) (data d mode bs) bs := by
  intro j hj i
  rw [byte,data,Product.pack_left]
  let rows : Compile.State (bs.length+1) 8 := fun r bit => (bs[r.val]?.getD 0).toBitVec.getLsbD bit.val
  change Compile.view (Compile.pack rows) _ _ = _
  rw [Compile.view_pack]
  simp [rows,Nat.min_eq_left (Nat.le_of_lt hj),List.getElem?_eq_getElem hj]

theorem encoded (d : Directory) (mode : Option Nat) (bs : Bytes) (pc len : Nat)
    (l : Layout (raw bs.length) m) (f : Frame m) (stored : l.get f=data d mode bs) :
    Encoded (ports bs.length pc l).bytes f ((bs.drop pc).take len) := by
  intro j hj i
  have bound : pc+j < bs.length := by simp at hj; omega
  rw [List.getElem_take,List.getElem_drop]
  exact (congrFun stored _).trans (data_bytes d mode bs _ bound i)

theorem ready (d : Directory) (mode : Option Nat) (bs : Bytes) (pc : Nat)
    (l : Layout (raw bs.length) m) (f : Frame m) (stored : l.get f=data d mode bs) (valid : BatchPolicy.Valid d) :
    BatchContext.Ready (ports bs.length pc l).calls f d mode :=
  BatchWire.ready _ f d mode valid (by rw [Layout.inside_get,stored,data,Product.right_get])

end RegScript.NanoBase.BatchRecord
