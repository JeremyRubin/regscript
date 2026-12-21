namespace RegScript.CSource.Repeat

/-- Each address names a complete scalar subobject. The caller supplies
live, disjoint locations for the fields of its frame, reader, machine and
active ordinal slot. A size_t cursor is 64 bits in this source check. -/
inductive Field where
  | visits | length | stop | ordinal | machineOrdinal | cursor
  deriving DecidableEq

inductive Scalar where
  | byte (value : UInt8) | half (value : UInt16) | word (value : UInt32) | size (value : UInt64)
  deriving DecidableEq

abbrev Heap := Nat → Option Scalar

structure Locations where
  addr : Field → Nat
  disjoint : Function.Injective addr

def put (p : Locations) (h : Heap) (f : Field) (v : Scalar) : Heap :=
  fun a => if a = p.addr f then some v else h a

end RegScript.CSource.Repeat
