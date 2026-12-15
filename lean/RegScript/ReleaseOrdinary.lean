import RegScript.ReleasePolicy
import RegScript.CSourceCompute

namespace RegScript.ReleaseMachine
open VM

private def readValue (ord : Option Nat) : Op Bytes := ReleaseWords.operand (effects ord)

private def writeUnsigned (dst n w : Nat) : Op Unit := do
  guard (1 ≤ w ∧ w ≤ 8 ∧ n < 256^w)
  write dst (bigEndian n w)

private def slice (ord : Option Nat) (dst : Nat) : Op Unit := do
  let flags ← codeByte
  let v ← source ord (flags &&& 63)
  let start := (← codeByte).toNat
  let len := (← codeByte).toNat
  let out := (← codeByte).toNat
  let iter ← if flags &&& 64 != 0 then liftM ord else pure 0
  let unit := if flags ≥ 128 then 8 else 1
  let offset := (start + iter * len) * unit
  let bits := len * unit
  guard (out > 0 ∧ bits ≤ 8*out ∧ offset+bits ≤ 8*v.length)
  debit (units out)
  write dst (bigEndian (field (unsigned v) (8*v.length) offset bits) out)

private def digits (ord : Option Nat) (dst : Nat) : Op Unit := do
  let v ← readValue ord
  let offset := (← codeByte).toNat
  let w := (← codeByte).toNat
  let n := (← codeByte).toNat
  guard (1 ≤ w ∧ w ≤ 8 ∧ 1 ≤ n ∧ n ≤ 64 ∧ offset+w*n ≤ 8*v.length)
  debit n
  write dst ((List.range n).map (fun i => (field (unsigned v) (8*v.length) (offset+i*w) w).toUInt8))

private def joinBits (ord : Option Nat) (dst : Nat) : Op Unit := do
  let high ← readValue ord
  let low ← readValue ord
  guard (high.length ≤ 8 ∧ low.length ≤ 8)
  let shift := (← codeByte).toNat
  let w := (← codeByte).toNat
  guard (shift ≤ 64 ∧ unsigned low < 2^shift)
  writeUnsigned dst (unsigned high * 2^shift + unsigned low) w

private def sumAbs (ord : Option Nat) (dst : Nat) : Op Unit := do
  let v ← readValue ord
  let pivot := (← codeByte).toNat
  let w := (← codeByte).toNat
  guard (v.length ≤ 64)
  debit v.length
  let total := v.foldl (fun n x => n+(x.toNat-pivot)+(pivot-x.toNat)) 0
  writeUnsigned dst total w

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

private def hashVector (host : Host) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let w := (← codeByte).toNat
  guard (1 ≤ w ∧ w ≤ 32)
  let v ← segments ord
  let data := v.flatten
  guard (data.length ≤ 1024)
  debit (blocks data.length + units v.length)
  let digest ← liftM (hashN host.context w data)
  hashCount 1 (blocks data.length)
  write dst digest

private def chain (cost : Nat → Nat → Nat → Nat → Nat → Nat)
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
  let digest ← liftM (chainRounds host.context pre width size first rounds state)
  hashCount rounds (rounds * blocks (pre.length + width + size))
  write dst digest

private def path (cost : Nat → Nat → Nat → Nat) (host : Host) (ord : Option Nat) (dst : Nat) : Op Unit := do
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
    liftM (hashN host.context size (pre ++ bigEndian 0 width ++ bigEndian index width ++ node))
  let (root, _) ← liftM (pathLevels host.context pre width size 0 index depth node {stream := siblings})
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
  | 1 => hashVector host ord dst
  | 3 => slice ord dst
  | 4 => joinBits ord dst
  | 6 =>
    let parts ← segments ord
    let bs := parts.flatten
    guard (bs.length ≤ 520)
    debit (units bs.length)
    write dst bs
  | 7 => path (if fromC then CSource.Compute.path else Compute.path) host ord dst
  | 9 => digits ord dst
  | 10 => sumAbs ord dst
  | 11 => if fromC then sourcePolicy host ords offset dst else policy host ords offset dst
  | 12 => verifyEqual ord dst
  | 13 => sigHash host dst
  | 14 => chain (if fromC then CSource.Compute.chain else Compute.chain) host ord dst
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
  simp [sourceOrdinary, ordinary, execute, sourcePolicy_eq, c, p]

end RegScript.ReleaseMachine
