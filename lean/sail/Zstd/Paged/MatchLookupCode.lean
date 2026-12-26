import Link.Image

/-! Both slot lookups have the same tape load and extraction, using
    registers a0..a4 at the destination and a2..a6 at the source. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

inductive Lookup where
  | dest
  | src

def Lookup.start : Lookup → Nat
  | .dest => 45
  | .src => 72

def Lookup.x : Lookup → Nat
  | .dest => 10
  | .src => 12

def Lookup.shr : Lookup → Alu → Nat → Nat → Nat
  | .dest => Alu.right
  | .src => Alu.shift

def Lookup.prefix (l : Lookup) (op : Alu) (w : Registers) :=
  let i := l.shr op (w l.x) 11
  let t := put (put w (l.x+1) i) (l.x+3) (l.shr op (w l.x) 17)
  put t (l.x+2) (op.plus i 0)

def Lookup.access (l : Lookup) (op : Alu) (w : Registers) (tape : Nat) :=
  let i := w (l.x+1)
  let lo := op.left i 1
  let hi := op.left i 3
  let t := put (put (put w (l.x+2) lo) (l.x+3) hi) (l.x+4) tape
  let scale := op.subWord hi lo
  let off := op.plus scale (2^64-384)
  let u := put (put (put t (l.x+3) scale) (l.x+2) off) (l.x+2) (op.shift off 3)
  put u (l.x+4) (op.plus tape (op.shift off 3))

def Lookup.low (l : Lookup) (op : Alu) (w : Registers) (lo : Nat) :=
  put (put w (l.x+2) lo) (l.x+3) (op.mask (w (l.x+3)) 6)

def Lookup.high (l : Lookup) (op : Alu) (w : Registers) (hi : Nat) :=
  let t := put (put w (l.x+4) hi) (l.x+4) (op.left hi 8)
  put t (l.x+2) (op.join (op.left hi 8) (w (l.x+2)))

def Lookup.extract (l : Lookup) (op : Alu) (w : Registers) :=
  let bits := op.shift (w (l.x+2)) (w (l.x+3))
  put (put w (l.x+2) bits) (l.x+2) (op.mask bits 63)

structure LookupCode (code : List Insn) (start : Nat) : Prop where
  first : ∀ (l : Lookup) op w, runSegment code op 4 (start+l.start) w =
    let r := l.prefix op w
    if r (l.x+3) = 0 then .tail (address (start+l.start+19)) r
    else .tail (address (start+l.start+4)) r
  tape : ∀ (l : Lookup) op w, runSegment code op 7 (start+l.start+4) w =
    .read 8 (op.plus (w 18) 16) fun ptr =>
      .tail (address (start+l.start+11)) (l.access op w ptr)
  byte : ∀ (l : Lookup) op w, runSegment code op 3 (start+l.start+11) w =
    .read 1 (op.plus (w (l.x+4)) 0) fun lo =>
      let r := l.low op w lo
      if r (l.x+3) < w 23 then .tail (address (start+l.start+17)) r
      else .tail (address (start+l.start+14)) r
  pair : ∀ (l : Lookup) op w, runSegment code op 3 (start+l.start+14) w =
    .read 1 (op.plus (w (l.x+4)) 1) fun hi =>
      .tail (address (start+l.start+17)) (l.high op w hi)
  result : ∀ (l : Lookup) op w, runSegment code op 2 (start+l.start+17) w =
    .tail (address (start+l.start+19)) (l.extract op w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
