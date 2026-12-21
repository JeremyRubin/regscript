import RegScript.Common

namespace RegScript.VM

def blocks (size : Nat) : Nat := (size + 72) / 64

def field (value : Nat) (sourceBits offset width : Nat) : Nat :=
  (value >>> (sourceBits - (offset + width))) % (2 ^ width)

/-- The result stack has its newest value first. Each group contributes its
oldest value first to the hash or join. A later group sees the popped stack. -/
def segments (st : Machine) (iteration : Option Nat)
    (count : UInt8) (selectors : Bytes) : Option (List Bytes × Machine) := do
  guard (count.toNat == selectors.length && selectors.length ≤ 64)
  let st ← st.debit (units selectors.length)
  let mut stack := st.stack
  let mut reversed : List Bytes := []
  for sel in selectors do
    if sel.toNat ≥ 0x80 && sel.toNat ≤ 0xbf then
      let n := sel.toNat - 0x80 + 1
      guard (n ≤ stack.length && reversed.length + n ≤ 64)
      reversed := stack.take n ++ reversed
      stack := stack.drop n
    else
      guard (reversed.length < 64)
      let value ← st.source iteration sel
      reversed := value :: reversed
  let st ← st.debit (units reversed.length)
  return (reversed.reverse, { st with stack })

def hashN (ctx : Context) (n : Nat) (bytes : Bytes) : Option Bytes := do
  let digest := ctx.sha256 bytes
  guard (digest.length == 32)
  return digest.take n

/-- Apply the addressed hash at each successive step of a chain. -/
def chainRounds (ctx : Context) (pre : Bytes) (width n first : Nat) :
    Nat → Bytes → Option Bytes
  | 0, value => some value
  | rounds + 1, value => do
    let next ← hashN ctx n (pre ++ bigEndian first width ++ value)
    chainRounds ctx pre width n (first + 1) rounds next

def chain (ctx : Context) (iteration : Option Nat) (dst : Nat)
    (stateSel startSel stop packed count : UInt8) (selectors : Bytes)
    (st : Machine) : Option Machine := do
  let state ← st.source iteration stateSel
  let startBytes ← st.source iteration startSel
  let width := packed.toNat / 32 + 1
  let n := packed.toNat % 32 + 1
  let first := unsigned startBytes
  guard (state.length == n && startBytes.length ≤ 8 && first ≤ stop.toNat &&
    stop.toNat ≤ 256 ^ width)
  let (parts, st) ← segments st iteration count selectors
  let pre := parts.flatten
  guard (parts.length + 2 ≤ 64 && pre.length + width + n ≤ 1024)
  let rounds := stop.toNat - first
  let setup := 1 + units (parts.length + 2)
  let work := if rounds == 0 then setup else
    setup + pre.length / 64 + rounds * blocks (pre.length % 64 + width + n)
  let st ← st.debit work
  let value ← chainRounds ctx pre width n first rounds state
  st.write dst value

/-- Read one sibling per level, hashing the children in index order. -/
def pathLevels (ctx : Context) (pre : Bytes) (width n level index : Nat) :
    Nat → Bytes → Machine → Option (Bytes × Machine)
  | 0, node, st => some (node, st)
  | depth + 1, node, st => do
    let (sibling, next) ← st.read n
    let children := if index % 2 == 0 then node ++ sibling else sibling ++ node
    let parent ← hashN ctx n (pre ++ bigEndian (level + 1) width ++ bigEndian (index / 2) width ++ children)
    pathLevels ctx pre width n (level + 1) (index / 2) depth parent next

def path (ctx : Context) (iteration : Option Nat) (dst : Nat)
    (prefixSel indexSel mode packed nodeSel : UInt8) (st : Machine) :
    Option Machine := do
  let pre ← st.source iteration prefixSel
  let encodedIndex ← st.source iteration indexSel
  let index := unsigned encodedIndex
  let width := packed.toNat / 32 + 1
  let n := packed.toNat % 32 + 1
  let parentSize := pre.length + 2 * width + 2 * n
  guard (encodedIndex.length ≤ 8 && index < 256 ^ width && parentSize ≤ 1024)
  let depth := mode.toNat % 128
  let hashLeaf := mode.toNat ≥ 128
  let work := 1 + units (2 + depth) + depth * (blocks parentSize + units 5) +
    (if hashLeaf then blocks (parentSize - n) + units 4 else 0)
  let st ← st.debit work
  let (initialNode, st) ← if nodeSel == 0xff then st.read n else do
    let value ← st.source iteration nodeSel
    guard (value.length == n)
    pure (value, st)
  let node ← if hashLeaf then
    hashN ctx n (pre ++ bigEndian 0 width ++ bigEndian index width ++ initialNode)
    else pure initialNode
  let (root, final) ← pathLevels ctx pre width n 0 index depth node st
  final.write dst root

/-- The modifier belongs to the instruction. Only the resulting type
byte is supplied by a register, before any destination write. -/
def hashType (st : Machine) (operand : UInt8) : Option UInt8 := do
  let src := operand &&& 0xbf
  if h : 0x10 ≤ src.toNat ∧ src.toNat < 0x1f then
    let [t] := st.registers ⟨src.toNat - 16, by omega⟩ | none
    return t
  return src

def codePosition (offset : Nat) (operand : UInt8) : Nat :=
  if operand &&& 0x40 == 0 then 0xffffffff else offset

/-- Execute the operands of one base instruction after its dispatch debit.
The caller handles structured control and policy instructions. -/
def base (ctx : Context) (offset : Nat) (iteration : Option Nat) (header : UInt8)
    (args : Bytes) (st : Machine) : Option Machine := do
  let dst := header.toNat % 16
  match header.toNat / 16, args with
  | 0, [n] =>
    guard (n != 0)
    let (value, st) ← st.read n.toNat
    st.write dst value
  | 1, n :: count :: selectors =>
    guard (1 ≤ n.toNat && n.toNat ≤ 32)
    let (parts, st) ← segments st iteration count selectors
    let data := parts.flatten
    guard (data.length ≤ 1024)
    let st ← st.debit (blocks data.length + units parts.length)
    st.write dst (← hashN ctx n.toNat data)
  | 3, [flags, start, size, out] =>
    let source ← st.source iteration (flags &&& 63)
    let i ← if flags.toNat &&& 64 != 0 then iteration else some 0
    let unit := if flags.toNat ≥ 128 then 8 else 1
    let offset := (start.toNat + i * size.toNat) * unit
    let width := size.toNat * unit
    guard (out != 0 && width ≤ 8 * out.toNat && offset + width ≤ 8 * source.length)
    let st ← st.debit (units out.toNat)
    st.write dst (bigEndian (field (unsigned source) (8 * source.length) offset width) out.toNat)
  | 4, [hi, lo, shift, out] =>
    let high ← st.source iteration hi
    let low ← st.source iteration lo
    guard (high.length ≤ 8 && low.length ≤ 8 && shift.toNat ≤ 64 &&
      1 ≤ out.toNat && out.toNat ≤ 8 && unsigned low < 2 ^ shift.toNat)
    let v := (unsigned high <<< shift.toNat) + unsigned low
    guard (v < 256 ^ out.toNat)
    st.write dst (bigEndian v out.toNat)
  | 6, count :: selectors =>
    let (parts, st) ← segments st iteration count selectors
    let total := (parts.map List.length).sum
    guard (total ≤ 520)
    let st ← st.debit (units total)
    st.write dst parts.flatten
  | 7, [pre, index, mode, packed, node] =>
    path ctx iteration dst pre index mode packed node st
  | 9, [sel, start, width, count] =>
    let source ← st.source iteration sel
    guard (1 ≤ width.toNat && width.toNat ≤ 8 && 1 ≤ count.toNat && count.toNat ≤ 64 &&
      start.toNat + width.toNat * count.toNat ≤ 8 * source.length)
    let st ← st.debit count.toNat
    let value := unsigned source
    st.write dst ((List.range count.toNat).map (fun i =>
      UInt8.ofNat (field value (8 * source.length) (start.toNat + i * width.toNat) width.toNat)))
  | 10, [sel, pivot, out] =>
    let source ← st.source iteration sel
    guard (source.length ≤ 64 && 1 ≤ out.toNat && out.toNat ≤ 8)
    let st ← st.debit source.length
    let total := source.foldl (fun s b =>
      s + (b.toNat - pivot.toNat) + (pivot.toNat - b.toNat)) 0
    guard (total < 256 ^ out.toNat)
    st.write dst (bigEndian total out.toNat)
  | 12, src :: rest =>
    let left ← st.source iteration (UInt8.ofNat dst)
    let right ← if src == 0xff then do
      let n :: literal := rest | none
      guard (literal.length == n.toNat)
      pure literal
    else do
      guard rest.isEmpty
      st.source iteration src
    let st ← st.debit (units (max left.length right.length))
    guard (left == right)
    return st
  | 13, [operand] =>
    let t ← hashType st operand
    guard ([0, 1, 2, 3, 0x81, 0x82, 0x83].contains t)
    let st ← st.debit 25
    let digest ← ctx.sighash (codePosition offset operand) t
    guard (digest.length == 32)
    st.write dst digest
  | 14, state :: start :: stop :: packed :: count :: selectors =>
    chain ctx iteration dst state start stop packed count selectors st
  | _, _ => none

end RegScript.VM
