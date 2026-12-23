import RegScript.ReleaseHashFields
import RegScript.CSource.Hash.Vector
import RegScript.CSource.Value.Join
import RegScript.ReleasePolicy
import RegScript.ReleaseFieldOps
import RegScript.ReleaseHashRounds
import RegScript.CSource.Dispatch.Base
import RegScript.CSource.Value.Compare
import RegScript.CSource.Charge.Receipt
import RegScript.CSource.Memory.Bounds

namespace RegScript.ReleaseMachine
open VM CSource

def readValue (fromC : Bool) (ord : Option Nat) : Op Bytes := ReleaseEffects.operand fromC ord

def sliceOut (fromC : Bool) (v : Bytes) (byteMode : Bool) (start len out : Nat) : Option Bytes := do
  let unit := if byteMode then 8 else 1
  let i := start * unit
  let bits := len * unit
  guard (out > 0 ∧ bits ≤ 8*out ∧ i+bits ≤ 8*v.length)
  return if fromC then CSource.ReleaseFieldOps.slice v byteMode start len out
    else bigEndian (field (unsigned v) (8*v.length) i bits) out

theorem sliceOut_eq (v : Bytes) (bytes : Bool) (start len out : Nat) :
    sliceOut true v bytes start len out = sliceOut false v bytes start len out := by
  let u : Nat := if bytes then 8 else 1
  by_cases good : out > 0 ∧ len*u ≤ 8*out ∧ start*u+len*u ≤ 8*v.length
  · have ok := CSource.ReleaseFieldOps.slice_eq v bytes start len out
      (by simpa only [Nat.add_mul] using good.2.2) good.2.1
    simp only [sliceOut, Bool.false_eq_true, ↓reduceIte, ok]
  · dsimp [u] at good
    simp only [sliceOut, guard, good, ↓reduceIte]
    rfl

def slice (fromC : Bool) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let flags ← (ReleaseEffects.choose fromC ord).codeByte
  let v ← (ReleaseEffects.choose fromC ord).source (flags &&& (if fromC then ValueSlice.rules.selector else 63))
  let start := (← (ReleaseEffects.choose fromC ord).codeByte).toNat
  let len := (← (ReleaseEffects.choose fromC ord).codeByte).toNat
  let out ← (ReleaseEffects.choose fromC ord).codeByte
  let indexed := if fromC then ValueSlice.rules.indexed else 64
  let iter ← if flags &&& indexed != 0 then liftM ord else pure 0
  let bytes := if fromC then ValueSlice.bytes flags else decide (flags ≥ 128)
  let result ← liftM (sliceOut fromC v bytes (start + iter*len) len out.toNat)
  debit (if fromC then ReleaseFieldOps.sliceCharge out else units out.toNat)
  (ReleaseEffects.choose fromC ord).write dst result

def digitsOut (fromC : Bool) (v : Bytes) (off : Nat) (w : UInt8) (n : Nat) : Option Bytes := do
  if fromC then guard (ValueDigits.fits off w.toNat n v.length)
  else guard (1 ≤ w.toNat ∧ w.toNat ≤ 8 ∧ 1 ≤ n ∧ n ≤ 64 ∧ off+w.toNat*n ≤ 8*v.length)
  return if fromC then CSource.ReleaseFieldOps.digits v off w n else
    (List.range n).map (fun i => (field (unsigned v) (8*v.length) (off+i*w.toNat) w.toNat).toUInt8)

theorem digitsOut_eq (v : Bytes) (off : Nat) (w : UInt8) (n : Nat) :
    digitsOut true v off w n = digitsOut false v off w n := by
  unfold digitsOut
  simp only [guard, ValueDigits.fits_iff, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    rw [CSource.ReleaseFieldOps.digits_eq _ _ _ _ h.1 h.2.1 h.2.2.2.2]
  · rfl

def digits (fromC : Bool) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let v ← readValue fromC ord
  let offset := (← (ReleaseEffects.choose fromC ord).codeByte).toNat
  let w ← (ReleaseEffects.choose fromC ord).codeByte
  let n := (← (ReleaseEffects.choose fromC ord).codeByte).toNat
  let out ← liftM (digitsOut fromC v offset w n)
  debit n
  (ReleaseEffects.choose fromC ord).write dst out

def joinOut (fromC : Bool) (a b : Bytes) (shift width : UInt8) : Option Bytes := do
  guard (a.length ≤ 8 ∧ b.length ≤ 8)
  if fromC then CSource.ReleaseFieldOps.joined a b shift width
  else CSource.ReleaseFieldOps.joinedSpec a b shift.toNat width.toNat

theorem joinOut_eq (a b : Bytes) (shift w : UInt8) :
    joinOut true a b shift w = joinOut false a b shift w := by
  unfold joinOut
  simp only [guard, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    rw [CSource.ReleaseFieldOps.joined_eq a b shift w h.1 h.2]
  · rfl

/-- In C an oversized operand fails before the shift and width reads.
The independent evaluator checks the lengths after reading both bytes.
Neither reader failure nor a failed join exposes an intermediate state. -/
def joinChecked (read : Op UInt8) (put : Bytes → Op Unit) (a b : Bytes) : Op Unit := do
  guard (a.length ≤ ValueJoin.rules.high ∧ b.length ≤ ValueJoin.rules.low)
  let shift ← read
  let width ← read
  put (← liftM (ReleaseFieldOps.joined a b shift width))

theorem joinChecked_eq (read : Op UInt8) (put : Bytes → Op Unit) (a b : Bytes) :
    joinChecked read put a b = (do
      let shift ← read
      let width ← read
      put (← liftM (joinOut false a b shift width))) := by
  by_cases ok : a.length ≤ 8 ∧ b.length ≤ 8
  · simp only [joinChecked, ValueJoin.fields, joinOut, ok, guard, ↓reduceIte, Bool.false_eq_true,
      ReleaseFieldOps.joined_eq _ _ _ _ ok.1 ok.2]
    rfl
  · funext s
    simp only [joinChecked, ValueJoin.fields, joinOut, ok, guard, ↓reduceIte, Bool.false_eq_true]
    cases one : read s with
    | none => simp only [bind, StateT.bind, one]; rfl
    | some p =>
      cases two : read p.2 <;>
        simp only [bind, StateT.bind, one, two, Option.bind_some] <;> rfl

def joinBits (fromC : Bool) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let high ← readValue fromC ord
  let low ← readValue fromC ord
  let io := ReleaseEffects.choose fromC ord
  if fromC then joinChecked io.codeByte (io.write dst) high low
  else do
    let shift ← io.codeByte
    let w ← io.codeByte
    io.write dst (← liftM (joinOut false high low shift w))

def sumOut (fromC : Bool) (v : Bytes) (pivot w : UInt8) : Option Bytes := do
  guard (v.length ≤ 64)
  if fromC then CSource.ReleaseFieldOps.sum v pivot w
  else
    CSource.ReleaseFieldOps.fixed (v.foldl (fun n x => n+(x.toNat-pivot.toNat)+(pivot.toNat-x.toNat)) 0) w.toNat

theorem sumOut_eq (v : Bytes) (pivot w : UInt8) :
    sumOut true v pivot w = sumOut false v pivot w := by
  unfold sumOut
  simp only [guard, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    rw [CSource.ReleaseFieldOps.sum_eq v pivot w h]
  · rfl

def sumAbs (fromC : Bool) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let v ← readValue fromC ord
  let pivot ← (ReleaseEffects.choose fromC ord).codeByte
  let w ← (ReleaseEffects.choose fromC ord).codeByte
  guard (v.length ≤ (if fromC then ValueSum.program.bound else 64))
  debit v.length
  (ReleaseEffects.choose fromC ord).write dst (← liftM (sumOut fromC v pivot w))

def verifyEqual (fromC : Bool) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let a ← (ReleaseEffects.choose fromC ord).source dst.toUInt8
  let sel ← (ReleaseEffects.choose fromC ord).codeByte
  let marker := if fromC then VerifyEqual.program.marker else 0xff
  let b ← if sel = marker then do
    ReleaseEffects.takeCode fromC (← (ReleaseEffects.choose fromC ord).codeByte).toNat
  else (ReleaseEffects.choose fromC ord).source sel
  debit (if fromC then VerifyEqual.cost a.length b.length else units (max a.length b.length))
  guard (if fromC then CSource.VerifyEqual.equalBytes a b else a == b)

private def cachedDigest (host : Host) : CSource.Sighash.HostDigest := fun site flag => do
  let bytes ← host.context.sighash site.toNat flag
  if fits : bytes.length = 32 then some ⟨bytes, fits⟩ else none

def sigHash (fromC : Bool) (host : Host) (ord : Option Nat) (offset dst : Nat) : Op Unit := do
  let operand ← (ReleaseEffects.choose fromC ord).codeByte
  debit (if fromC then Sighash.program.cost else 25)
  let flag ← liftM (hashType {registers := (← get).registers} operand)
  let pos := (codePosition offset operand).toUInt32
  changeCache (fun cache => if fromC then Sighash.select cache pos else cache.atSite pos)
  let prior ← getCache
  let fetch := if fromC then CSource.Sighash.lookup else CSource.Sighash.cached
  let (digest, cache) ← liftM (fetch (cachedDigest host) prior flag)
  changeCache fun _ => cache
  let bytes := if fromC then digest.val.take Sighash.program.width else digest.val
  (ReleaseEffects.choose fromC ord).write dst bytes

def hashVector (fromC : Bool) (host : Host) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let (w,count) ← ReleaseHashFields.read (ReleaseEffects.choose fromC ord).codeByte
  let v ← ReleaseEffects.segmentList fromC ord count
  let n := if fromC then HashVector.totalLength v else v.flatten.length
  guard (n ≤ (if fromC then HashVector.rules.maxBytes else 1024))
  debit (if fromC then Price.vector .word64 n v.length else blocks n + units v.length)
  let digest ← liftM (if fromC then CSource.HashExec.digestN host.context v w else hashN host.context w v.flatten)
  hashCount 1 (if fromC then Price.pad .word64 n else blocks n)
  (ReleaseEffects.choose fromC ord).write dst digest

/-- Both hash helpers reject a wide index before reading any of the
subsequent operands. Keep that boundary in the stateful interpreter. -/
def withIndex (fromC : Bool) (bs : Bytes) (next : Nat → Op Unit) : Op Unit :=
  if fromC then do
    next (← liftM ((WordLoop.index bs).map UInt64.toNat))
  else do
    guard (bs.length ≤ 8)
    next (unsigned bs)

theorem withIndex_eq (bs : Bytes) (next : Nat → Op Unit) :
    withIndex true bs next = withIndex false bs next := by
  simp only [withIndex, WordLoop.index_eq, CSource.HashExec.readInteger_eq, guard, Bool.false_eq_true, ↓reduceIte]
  by_cases short : bs.length ≤ 8 <;> simp only [short, ↓reduceIte] <;> rfl

def chain (fromC : Bool) (cost : Nat → Nat → Nat → Nat → Nat → Nat)
    (host : Host) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let state ← readValue fromC ord
  let start ← readValue fromC ord
  let stop := (← (ReleaseEffects.choose fromC ord).codeByte).toNat
  let packed := (← (ReleaseEffects.choose fromC ord).codeByte).toNat
  withIndex fromC start fun first => do
    let parts ← ReleaseEffects.segments fromC ord
    let pre := if fromC then HashVector.totalLength parts else parts.flatten.length
    let width := if fromC then HashChain.counterWidth packed else 1 + packed/32
    let size := if fromC then HashChain.nodeSize packed else 1 + packed%32
    let limit := if fromC then HashChain.rules.parts else 62
    let capacity := if fromC then HashChain.rules.capacity else 1024
    guard (parts.length ≤ limit ∧ pre + width + size ≤ capacity ∧ state.length = size ∧ first ≤ stop)
    let rounds := stop - first
    debit (cost pre parts.length width size rounds)
    let digest ← liftM (CSource.ReleaseHashRounds.chain fromC host.context parts width size first stop state)
    let n := pre + width + size
    hashCount rounds (if fromC then Price.chainBlocks .word64 rounds n else rounds * blocks n)
    (ReleaseEffects.choose fromC ord).write dst digest

def path (fromC : Bool) (cost : Nat → Nat → Nat → Nat) (host : Host) (ord : Option Nat) (dst : Nat) : Op Unit := do
  let pre ← readValue fromC ord
  let indexBytes ← readValue fromC ord
  withIndex fromC indexBytes fun index => do
    let mode ← (ReleaseEffects.choose fromC ord).codeByte
    let packed ← (ReleaseEffects.choose fromC ord).codeByte
    let sel ← (ReleaseEffects.choose fromC ord).codeByte
    let width := if fromC then HashPath.width packed else 1 + packed.toNat/32
    let size := if fromC then HashPath.nodeBytes packed else 1 + packed.toNat%32
    let depth := if fromC then HashPath.depth mode else mode.toNat%128
    let leaf := if fromC then HashPath.hasLeaf mode else mode.toNat/128
    if fromC then guard (HashPath.fits packed index) else guard (index < 256^width)
    let marker := if fromC then HashPath.rules.input.marker else 0xff
    let node ← if sel = marker then (ReleaseEffects.choose fromC ord).takeStream size else (ReleaseEffects.choose fromC ord).source sel
    guard (node.length = size)
    let siblings ← (ReleaseEffects.choose fromC ord).takeStream (depth*size)
    let parentSize := if fromC then HashPath.parentBytes pre.length width size else pre.length + 2*width + 2*size
    guard (parentSize ≤ (if fromC then HashPath.rules.input.capacity else 1024))
    debit (cost parentSize depth leaf)
    let node ← if leaf = 0 then pure node else do
      liftM (if fromC then ReleaseHashRounds.leaf host.context pre width size index node
        else hashN host.context size [pre,bigEndian 0 width,bigEndian index width,node].flatten)
    let root ← liftM (CSource.ReleaseHashRounds.path fromC host.context pre width size index depth node siblings)
    let logical := if fromC then Price.logical .word64 parentSize size depth leaf
                   else depth*blocks parentSize + leaf*blocks (parentSize-size)
    hashCount (if fromC then Price.pathCalls depth leaf else depth + leaf) logical
    (ReleaseEffects.choose fromC ord).write dst root

def baseTarget (fromC : Bool) (host : Host) (ord : Option Nat) (offset dst : Nat) :
    CSource.BaseExec.Target → Op Unit
  | .read => do
    let width := (← (ReleaseEffects.choose fromC ord).codeByte).toNat
    guard (width > 0)
    (ReleaseEffects.choose fromC ord).write dst (← (ReleaseEffects.choose fromC ord).takeStream width)
  | .helper (.hash op) => do
    if h : op < 16 then
      match (if fromC then CSource.HashExec.route op else CSource.HashExec.wire ⟨op,h⟩) with
      | some .vector => hashVector fromC host ord dst
      | some .path => path fromC (if fromC then Price.path .word64 else Compute.path) host ord dst
      | some .chain => chain fromC (if fromC then Price.chain .word64 else Compute.chain) host ord dst
      | none => failure
    else failure
  | .helper .slice => slice fromC ord dst
  | .helper .joinBits => joinBits fromC ord dst
  | .helper .join => do
    let parts ← ReleaseEffects.segments fromC ord
    let size := if fromC then ValueConcat.measure parts else parts.flatten.length
    guard (size ≤ 520)
    debit (if fromC then Charge.spanUnits .word64 size ValueConcat.rules.divisor else units size)
    let out := if fromC then ValueConcat.output parts (List.replicate 520 0) else parts.flatten
    (ReleaseEffects.choose fromC ord).write dst out
  | .helper .digits => digits fromC ord dst
  | .helper .sumAbs => sumAbs fromC ord dst
  | .helper .verifyEqual => verifyEqual fromC ord dst
  | .helper .sighash => sigHash fromC host ord offset dst
  | .reject => failure

def family (head : UInt8) : Fin 16 :=
  ⟨head.toNat / 16, by have bound := head.toNat_lt; omega⟩

def execute (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) : Op Unit :=
  let dst := head.toNat % 16
  let op := family head
  if op.val = 11 then policy host ords offset dst
  else baseTarget false host ords.head? offset dst (BaseExec.wire op)

def sourceExecute (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) : Op Unit :=
  HeaderProgram.ordinary head (sourcePolicy host ords offset)
    (fun op dst => baseTarget true host ords.head? offset dst (BaseExec.route op))

theorem sourceExecute_route (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) :
    sourceExecute host ords offset head =
      if (family head).val = 11 then sourcePolicy host ords offset (head.toNat % 16)
      else baseTarget true host ords.head? offset (head.toNat % 16) (BaseExec.route (family head)) :=
  HeaderProgram.ordinary_eq head _ _

def framed (f : Op Unit) (args : Bytes) (s : State) : Option State := do
  let (_, next) ← f.run {s with code := args}
  guard next.code.isEmpty
  return next

def ordinary (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) :=
  framed (execute host ords offset head)

def sourceOrdinary (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) :=
  framed (sourceExecute host ords offset head)

attribute [local irreducible] Price.run Price.pad CSource.Compute.code

private theorem bind_same {a : Op α} {left right : α → Op β}
    (h : ∀ x, left x = right x) : (a >>= left) = (a >>= right) := by
  rw [funext h]

private theorem after_guard {p : Prop} [Decidable p] {left right : Unit → Op β}
    (h : p → left () = right ()) :
    ((guard p : Op Unit) >>= left) = (guard p >>= right) := by
  unfold guard
  split
  · exact h (by assumption)
  · rfl

private theorem after_segmentList {n : Nat} {ord : Option Nat} {left right : List Bytes → Op β}
    (h : ∀ v, v.length ≤ 64 → left v = right v) :
    (segmentList ord n >>= left) = (segmentList ord n >>= right) := by
  funext s
  rw [← MemoryServices.segmentList_eq]
  change ((MemoryServices.segmentList ord n s).bind fun p => left p.1 p.2) =
    ((MemoryServices.segmentList ord n s).bind fun p => right p.1 p.2)
  cases read : MemoryServices.segmentList ord n s with
  | none => rfl
  | some p =>
    obtain ⟨v,t⟩ := p
    simp only [Option.bind_some,h v (MemoryServices.segmentList_bound read)]

theorem sourceVector_eq (host : Host) (ord : Option Nat) (dst : Nat) :
    hashVector true host ord dst = hashVector false host ord dst := by
  simp only [hashVector, ReleaseEffects.choose_eq, ReleaseEffects.segmentList_eq, HashVector.limits,
    HashVector.total_eq, HashExec.digestN_eq, Bool.false_eq_true, ↓reduceIte]
  apply bind_same; rintro ⟨w,n⟩
  apply after_segmentList; intro v count
  apply after_guard; intro len
  rw [Price.vector_eq _ _ _ len count, Price.pad_eq _ _ len]

theorem sourceChain_eq (host : Host) (ord : Option Nat) (dst : Nat) :
    chain true (Price.chain .word64) host ord dst = chain false Compute.chain host ord dst := by
  simp only [chain, readValue, ReleaseEffects.operand_eq, ReleaseEffects.choose_eq,
    ReleaseEffects.segments_eq, HashChain.counter_eq, HashChain.size_eq, HashChain.layout,
    HashVector.total_eq, withIndex_eq, ReleaseHashRounds.chain_eq, Bool.false_eq_true, ↓reduceIte]
  apply bind_same; intro state
  apply bind_same; intro start
  apply bind_same; intro stop
  apply bind_same; intro packed
  unfold withIndex
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply bind_same; intro _
  apply bind_same; intro parts
  apply after_guard; intro ok
  have rounds : stop.toNat - unsigned start ≤ 255 := by have := stop.toNat_lt; omega
  rw [Price.chain_eq _ _ _ _ _ _ ok.2.1 ok.1 rounds, Price.chainBlocks_eq _ _ _ rounds ok.2.1]

theorem sourcePath_eq (host : Host) (ord : Option Nat) (dst : Nat) :
    path true (Price.path .word64) host ord dst = path false Compute.path host ord dst := by
  simp only [path, readValue, ReleaseEffects.operand_eq, ReleaseEffects.choose_eq, withIndex_eq,
    HashPath.inputs, HashPath.width_eq, HashPath.size_eq, HashPath.parent_eq,
    HashPath.depth_eq, HashPath.leaf_eq, HashPath.fits_iff,
    ReleaseHashRounds.path_eq, Bool.false_eq_true, ↓reduceIte]
  apply bind_same; intro pre
  apply bind_same; intro index
  unfold withIndex
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply bind_same; intro _
  apply bind_same; intro mode
  apply bind_same; intro packed
  apply bind_same; intro sel
  apply after_guard; intro fits
  have width : 1 + packed.toNat/32 ≤ 8 := by have := packed.toNat_lt; omega
  simp only [ReleaseHashRounds.leaf_eq _ _ _ _ _ _ width fits]
  split
  all_goals
    apply bind_same; intro node
    apply bind_same; intro _
    apply bind_same; intro siblings
    apply after_guard; intro ok
    have levels : mode.toNat % 128 ≤ 127 := by omega
    have flag : mode.toNat / 128 ≤ 1 := by have := mode.toNat_lt; omega
    rw [Price.path_eq _ _ _ _ (by omega) levels flag, Price.pathCalls_eq _ _ levels flag,
      Price.logical_eq _ _ _ _ _ (by omega) (by omega) levels flag]

/-- At an admitted ordinary frame, substitute the imported policy switch
and word handlers, byte and truth loops, and the C CHAIN/PATH tariffs. -/
theorem sourceOrdinary_eq (host : Host) (ords : List Nat) (offset : Nat) (head : UInt8) :
    sourceOrdinary host ords offset head = ordinary host ords offset head := by
  have fetch : CSource.Sighash.lookup = CSource.Sighash.cached := funext fun callback => funext fun cache =>
    funext (CSource.Sighash.lookup_eq callback cache)
  have targets (t : CSource.BaseExec.Target) (ord : Option Nat) (dst : Nat) :
      baseTarget true host ord offset dst t = baseTarget false host ord offset dst t := by
    cases t with
    | read | reject => simp [baseTarget]
    | helper h =>
      cases h with
      | hash op =>
        by_cases hi : op < 16
        · have route := CSource.HashExec.route_eq ⟨op,hi⟩
          simp [baseTarget, hi, route, sourceVector_eq, sourceChain_eq, sourcePath_eq]
        · simp [baseTarget, hi]
      | join =>
        simp only [baseTarget, ReleaseEffects.choose_eq, ReleaseEffects.segments_eq,
          ValueConcat.measure_eq, ValueConcat.output_eq, Bool.false_eq_true, ↓reduceIte]
        apply bind_same; intro parts
        apply after_guard; intro fits
        rw [ValueConcat.charged _ fits, ValueConcat.cost_eq]
      | slice | digits | joinBits | sumAbs | verifyEqual | sighash =>
        simp [baseTarget, readValue, slice, digits, joinBits, sumAbs, verifyEqual, sigHash, Sighash.select_eq, Sighash.charge, Sighash.output, fetch,
          ValueSlice.masks, ValueSlice.bytes_eq, ReleaseFieldOps.sliceCharge_eq,
          sliceOut_eq, digitsOut_eq, joinChecked_eq, sumOut_eq, ValueSum.bound, VerifyEqual.selector, VerifyEqual.cost_eq,
          VerifyEqual.equalBytes_eq]
  simp [sourceOrdinary, sourceExecute_route, ordinary, execute, CSource.BaseExec.route_eq, sourcePolicy_eq, targets]

end RegScript.ReleaseMachine
