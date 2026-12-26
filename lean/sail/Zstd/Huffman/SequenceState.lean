import ZstdBlockHeader
import ZstdSequenceCode
import RegScript.ZstdBits

/-! The sequence-count parser consumes only the suffix following the
    literal payload. The literal record itself can contain a pointer
    to raw bytes or any of the Huffman cursors. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Sequences

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure Entry (domain : Nat → Prop) (u v : Registers) (a : RAM) (input : ByteArray)
    (base n : Nat) : Prop extends Fixed u v where
  state : v 10 = u 10
  out : v 13 = u 13
  limit : v 14 = u 14
  literals : v 8 = n
  next : v 9 = base
  left : v 18 = input.size
  within : n ≤ u 14
  small : u 14 ≤ 131072
  layout : Stack domain u
  top : base + input.size < 2^64
  source : Mapped domain input.size base
  bytes : ∀ i, i < input.size → (a (base + i)).toNat = Zstd.byteAt input i
  frame : Mapped domain 8 (u 10)

def width (input : ByteArray) :=
  let b := Zstd.byteAt input 0
  if b < 128 then 1 else if b = 255 then 3 else 2

def number (input : ByteArray) :=
  let b := Zstd.byteAt input 0
  if b < 128 then b else if b = 255 then 32512 + Zstd.little input 1 2
  else (b-128)*256 + Zstd.byteAt input 1

def mode (input : ByteArray) := Zstd.byteAt input (width input)

def suffix (input : ByteArray) := input.extract (width input+1) input.size

def advanced (u : Registers) (a : RAM) (input : ByteArray) (base : Nat) :=
  storeLE (storeLE a 8 (sp u+192) (base+width input+1)) 8 (sp u+200)
    (input.size-width input-1)

structure Emit (u r : Registers) (n start : Nat) : Prop extends Fixed u r where
  link : r 1 = address (start+250)
  state : r 10 = u 10
  output : r 11 = u 13
  literals : r 12 = sp u+96
  count : r 13 = n

structure TableCall (u r : Registers) (a : RAM) (base n count modes start : Nat) : Prop
    extends Fixed u r where
  link : r 1 = address (start+165)
  state : r 10 = u 10
  data : r 11 = sp u+192
  table : r 12 = readLE a 8 (u 10)
  ll : r 13 = 0
  mode : r 14 = modes/64
  frame : r 18 = u 10
  out : r 8 = u 13
  work : r 9 = readLE a 8 (u 10)
  modes : r 20 = base
  count : r 26 = count
  room : r 27 = u 14-n

def Reject (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (u : Registers) (a : RAM) (input : ByteArray) (base : Nat) :=
  ∃ k r b, Fixed u r ∧ (b = a ∨ b = advanced u a input base) ∧
    (Link.AtPC text domain s k (start+502) r b ∨
      r 11 = 0 ∧ Link.AtPC text domain s k (start+503) r b)

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start emit table : Nat)
    (u : Registers) (a : RAM) (input : ByteArray) (base n : Nat)
    (decoded : Option (Option (Nat × Nat × ByteArray))) : Prop :=
  match decoded with
  | none => Reject text domain s start u a input base
  | some none => ∃ k r, Emit u r n start ∧ Link.AtPC text domain s k emit r a
  | some (some (count,modes,tail)) =>
    width input < input.size ∧ count = number input ∧ modes = mode input ∧
    tail = suffix input ∧ 0 < count ∧ count ≤ (u 14-n)/3 ∧ modes%4 = 0 ∧
    ∃ k r, TableCall u r a (base+width input) n count modes start ∧
      Link.AtPC text domain s k table r (advanced u a input base)

structure Gate (code : List Insn) (start : Nat) : Prop where
  check : ∀ op t, runSegment code op 1 (start+130) t =
    if t 18 = 0 then .tail (address (start+502)) t else .tail (address (start+131)) t

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u v t r : Registers}
  {a : RAM} {input : ByteArray} {base n count start table emit fuel : Nat}

theorem Entry.load (h : Entry domain u v a input base n) (i : Nat) (inside : i < input.size) :
    Mapped domain 1 (base + i) ∧ readLE a 1 (base + i) = Zstd.byteAt input i := by
  refine ⟨fun p lo hi => h.source p (by omega) (by omega),?_⟩
  simp [readLE,h.bytes i inside]

theorem advanced.outside (u : Registers) (a : RAM) (input : ByteArray) (base i : Nat)
    (away : i < sp u+192 ∨ sp u+208 ≤ i) : advanced u a input base i = a i := by
  rw [advanced,store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]

theorem advanced.read (h : Entry domain u v a input base n) (present : width input < input.size) :
    readLE (advanced u a input base) 8 (sp u+192) = base+width input+1 ∧
    readLE (advanced u a input base) 8 (sp u+200) = (suffix input).size := by
  have := h.top
  constructor
  · refine (read_same _ _ ?_).trans (read_store a
      _ _ _ (by omega))
    exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
  rw [advanced,read_store _ _ _ _ (by omega),suffix,ByteArray.size_extract]
  omega


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Sequences
