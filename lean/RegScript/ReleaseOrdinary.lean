import RegScript.ReleasePolicy
import RegScript.ReleaseFieldOps
import RegScript.ReleaseHashRounds
import RegScript.CSourceCompute

namespace RegScript.ReleaseMachine
open VM

private def readValue (ord : Option Nat) : Op Bytes := ReleaseWords.operand (effects ord)

private def sliceOut (fromC : Bool) (v : Bytes) (byteMode : Bool) (start len out : Nat) : Option Bytes := do
  let unit := if byteMode then 8 else 1
  let i := start * unit
  let bits := len * unit
  guard (out > 0 ∧ bits ≤ 8*out ∧ i+bits ≤ 8*v.length)
  return if fromC then CSource.ReleaseFieldOps.slice v byteMode start len out
    else bigEndian (field (unsigned v) (8*v.length) i bits) out

private theorem sliceOut_eq (v : Bytes) (bytes : Bool) (start len out : Nat) :
    sliceOut true v bytes start len out = sliceOut false v bytes start len out := by
  let u : Nat := if bytes then 8 else 1
  by_cases good : out > 0 ∧ len*u ≤ 8*out ∧ start*u+len*u ≤ 8*v.length
  · have ok := CSource.ReleaseFieldOps.slice_eq v bytes start len out
      (by simpa only [Nat.add_mul] using good.2.2) good.2.1
    simp only [sliceOut, Bool.false_eq_true, ↓reduceIte, ok]
  · dsimp [u] at good
    simp only [sliceOut, guard, good, ↓reduceIte]
    rfl

private def slice (fromC : Bool) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let flags ← codeByte
  let v ← source ord (flags &&& 63)
  let start := (← codeByte).toNat
  let len := (← codeByte).toNat
  let out := (← codeByte).toNat
  let iter ← if flags &&& 64 != 0 then liftM ord else pure 0
  let result ← liftM (sliceOut fromC v (flags ≥ 128) (start + iter*len) len out)
  debit (units out)
  write dst result

private def digitsOut (fromC : Bool) (v : Bytes) (off : Nat) (w : UInt8) (n : Nat) : Option Bytes := do
  guard (1 ≤ w.toNat ∧ w.toNat ≤ 8 ∧ 1 ≤ n ∧ n ≤ 64 ∧ off+w.toNat*n ≤ 8*v.length)
  return if fromC then CSource.ReleaseFieldOps.digits v off w n else
    (List.range n).map (fun i => (field (unsigned v) (8*v.length) (off+i*w.toNat) w.toNat).toUInt8)

private theorem digitsOut_eq (v : Bytes) (off : Nat) (w : UInt8) (n : Nat) :
    digitsOut true v off w n = digitsOut false v off w n := by
  unfold digitsOut
  simp only [guard, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    rw [CSource.ReleaseFieldOps.digits_eq _ _ _ _ h.1 h.2.1 h.2.2.2.2]
  · rfl

private def digits (fromC : Bool) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let v ← readValue ord
  let offset := (← codeByte).toNat
  let w ← codeByte
  let n := (← codeByte).toNat
  let out ← liftM (digitsOut fromC v offset w n)
  debit n
  write dst out

private def joinOut (fromC : Bool) (a b : Bytes) (shift width : UInt8) : Option Bytes := do
  guard (a.length ≤ 8 ∧ b.length ≤ 8)
  if fromC then CSource.ReleaseFieldOps.joined a b shift width
  else CSource.ReleaseFieldOps.joinedSpec a b shift.toNat width.toNat

private theorem joinOut_eq (a b : Bytes) (shift w : UInt8) :
    joinOut true a b shift w = joinOut false a b shift w := by
  unfold joinOut
  simp only [guard, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    rw [CSource.ReleaseFieldOps.joined_eq a b shift w h.1 h.2]
  · rfl

private def joinBits (fromC : Bool) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let high ← readValue ord
  let low ← readValue ord
  let shift ← codeByte
  let w ← codeByte
  write dst (← liftM (joinOut fromC high low shift w))

private def sumOut (fromC : Bool) (v : Bytes) (pivot w : UInt8) : Option Bytes := do
  guard (v.length ≤ 64)
  if fromC then CSource.ReleaseFieldOps.sum v pivot w
  else
    CSource.ReleaseFieldOps.fixed (v.foldl (fun n x => n+(x.toNat-pivot.toNat)+(pivot.toNat-x.toNat)) 0) w.toNat

private theorem sumOut_eq (v : Bytes) (pivot w : UInt8) :
    sumOut true v pivot w = sumOut false v pivot w := by
  unfold sumOut
  simp only [guard, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    rw [CSource.ReleaseFieldOps.sum_eq v pivot w h]
  · rfl

private def sumAbs (fromC : Bool) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let v ← readValue ord
  let pivot ← codeByte
  let w ← codeByte
  guard (v.length ≤ 64)
  debit v.length
  write dst (← liftM (sumOut fromC v pivot w))

private def verifyEqual (ord : Option Nat) (dst : Nat) : Op Unit := do
  let a ← source ord dst.toUInt8
  let sel ← codeByte
  let b ← if sel = 0xff then do takeCode (← codeByte).toNat else source ord sel
  debit (units (max a.length b.length))
  guard (a = b)

private def sigHash (host : Host) (dst : Nat) : Op Unit := do
  let flag ← codeByte
  debit 25
  guard (flag ≤ 3 ∨ (0x81 ≤ flag ∧ flag ≤ 0x83))
  let s ← get
  let digest ← match s.cache flag with
    | some bs => pure bs
    | none => do
      let bs ← liftM (host.context.sighash s.site flag)
      guard (bs.length = 32)
      modify fun t => {t with cache := fun f => if f = flag then some bs else t.cache f}
      pure bs
  write dst digest

private def hashVector (fromC : Bool) (host : Host) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let w := (← codeByte).toNat
  guard (1 ≤ w ∧ w ≤ 32)
  let v ← segments ord
  let data := v.flatten
  guard (data.length ≤ 1024)
  debit (blocks data.length + units v.length)
  let digest ← liftM (if fromC then CSource.HashExec.digestN host.context v w else hashN host.context w data)
  hashCount 1 (blocks data.length)
  write dst digest

private def chain (fromC : Bool) (cost : Nat → Nat → Nat → Nat → Nat → Nat)
    (host : Host) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let state ← readValue ord
  let start ← readValue ord
  let stop := (← codeByte).toNat
  let packed := (← codeByte).toNat
  guard (start.length ≤ 8)
  let parts ← segments ord
  let pre := parts.flatten
  let width := 1 + packed/32
  let size := 1 + packed%32
  let first := unsigned start
  guard (parts.length ≤ 62 ∧ pre.length + width + size ≤ 1024 ∧ state.length = size ∧ first ≤ stop)
  let rounds := stop - first
  debit (cost pre.length parts.length width size rounds)
  let digest ← liftM (CSource.ReleaseHashRounds.chain fromC host.context parts width size first stop state)
  hashCount rounds (rounds * blocks (pre.length + width + size))
  write dst digest

private def path (fromC : Bool) (cost : Nat → Nat → Nat → Nat) (host : Host) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let pre ← readValue ord
  let indexBytes ← readValue ord
  guard (indexBytes.length ≤ 8)
  let mode := (← codeByte).toNat
  let packed := (← codeByte).toNat
  let sel ← codeByte
  let width := 1 + packed/32
  let size := 1 + packed%32
  let index := unsigned indexBytes
  let depth := mode%128
  let leaf := mode/128
  guard (index < 256^width)
  let node ← if sel = 0xff then takeStream size else source ord sel
  guard (node.length = size)
  let siblings ← takeStream (depth*size)
  let parentSize := pre.length + 2*width + 2*size
  guard (parentSize ≤ 1024)
  debit (cost parentSize depth leaf)
  let node ← if leaf = 0 then pure node else do
    let parts := [pre, bigEndian 0 width, bigEndian index width, node]
    liftM (if fromC then CSource.HashExec.digestN host.context parts size else hashN host.context size parts.flatten)
  let root ← liftM (CSource.ReleaseHashRounds.path fromC host.context pre width size index depth node siblings)
  hashCount (depth + leaf) (depth*blocks parentSize + leaf*blocks (parentSize-size))
  write dst root

private def execute (fromC : Bool) (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) : Op Unit := do
  let dst := head.toNat % 16
  let ord := ords.head?
  match head.toNat / 16 with
  | 0 =>
    let width := (← codeByte).toNat
    guard (width > 0)
    write dst (← takeStream width)
  | 1 => hashVector fromC host ord dst
  | 3 => slice fromC ord dst
  | 4 => joinBits fromC ord dst
  | 6 =>
    let parts ← segments ord
    let bs := parts.flatten
    guard (bs.length ≤ 520)
    debit (units bs.length)
    write dst bs
  | 7 => path fromC (if fromC then CSource.Compute.path else Compute.path) host ord dst
  | 9 => digits fromC ord dst
  | 10 => sumAbs fromC ord dst
  | 11 => if fromC then sourcePolicy host ords offset dst else policy host ords offset dst
  | 12 => verifyEqual ord dst
  | 13 => sigHash host dst
  | 14 => chain fromC (if fromC then CSource.Compute.chain else Compute.chain) host ord dst
  | _ => failure

private def framed (f : Op Unit) (args : Bytes) (s : State) : Option State := do
  let (_, next) ← f.run {s with code := args}
  guard next.code.isEmpty
  return next

def ordinary (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) :=
  framed (execute false host ords offset head)

def sourceOrdinary (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) :=
  framed (execute true host ords offset head)

/-- At an admitted ordinary frame, substitute the imported policy switch
and word handlers, byte and truth loops, and the C CHAIN/PATH tariffs. -/
theorem sourceOrdinary_eq (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) :
    sourceOrdinary host ords offset head = ordinary host ords offset head := by
  have c : CSource.Compute.chain = Compute.chain := funext fun a => funext fun b => funext fun n =>
    funext fun w => funext fun r => CSource.Compute.chain_eq a b n w r
  have p : CSource.Compute.path = Compute.path := funext fun a => funext fun d =>
    funext fun leaf => CSource.Compute.path_eq a d leaf
  simp [sourceOrdinary, ordinary, execute, sourcePolicy_eq, c, p, slice, digits, joinBits, sumAbs, sliceOut_eq, digitsOut_eq, joinOut_eq, sumOut_eq, hashVector, path, chain, CSource.HashExec.digestN_eq,
    CSource.ReleaseHashRounds.chain_eq, CSource.ReleaseHashRounds.path_eq]

end RegScript.ReleaseMachine
