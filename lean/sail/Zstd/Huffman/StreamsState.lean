import Zstd.Huffman.StreamsPrefixCode
import RegScript.ZstdBits

/-! Stream setup only touches the four cursor slots and the three
    unsigned fields following them. A cursor's offset is relative to
    the payload after the Huffman tree. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure Input (domain : Nat → Prop) (v : Registers) (m : RAM) (input : ByteArray) : Prop where
  count : v 8 ≤ 131072
  size : input.size ≤ 131072
  length : v 23 = input.size
  stack : v 2+188 ≤ v 12
  top : v 12 + input.size < 2^64
  source : Mapped domain input.size (v 12)
  bytes : ∀ i, i < input.size → (m (v 12 + i)).toNat = Zstd.byteAt input i

def Keep (v r : Registers) : Prop :=
  ∀ j, j ∉ [5,6,7,11,12,15,16,17,23,28] → r j = v j

def Stable (v : Registers) (m a : RAM) : Prop :=
  ∀ p, p < v 2+112 ∨ v 2+188 ≤ p → a p = m p

def clear (v : Registers) (m : RAM) := storeLE m 4 (v 2+176) 0

def setup (v : Registers) (m : RAM) (n : Nat) :=
  storeLE (storeLE (clear v m) 4 (v 2+180) n) 4 (v 2+184) n

def segment (v : Registers) := if v 19 = 0 then v 8 else (v 8+3)/4

def cursor (v : Registers) (a : RAM) (slot off left : Nat) :=
  storeLE (storeLE a 8 (v 2+slot) (v 12+off)) 4 (v 2+slot+8) left

def Reject (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (v : Registers) (m : RAM) :=
  ∃ k t a, Keep v t ∧ Stable v m a ∧
    (Link.AtPC text domain s k (start+502) t a ∨
      t 11 = 0 ∧ Link.AtPC text domain s k (start+503) t a)

structure First (v t : Registers) (input : ByteArray) : Prop where
  keep : Keep v t
  source : t 12 = v 12
  length : t 15 = Zstd.little input 0 2
  remaining : t 23 = input.size-6
  segment : t 11 = (v 8+3)/4

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

theorem Keep.trans (h : Keep v t) (g : Keep t u) : Keep v u :=
  fun j free => (g j free).trans (h j free)

theorem Keep.stack (h : Keep v t) : t 2 = v 2 := h 2 (by decide)

theorem Stable.store {p n x : Nat} (h : Stable v m a) (lo : v 2+112 ≤ p)
    (hi : p+n ≤ v 2+188) : Stable v m (storeLE a n p x) :=
  fun i free => (store_outside _ _ _ _ i (by omega)).trans (h i free)

theorem stableClear (v : Registers) (m : RAM) : Stable v m (clear v m) :=
  Stable.store (fun _ _ => rfl) (by omega) (by omega)

theorem stableSetup (v : Registers) (m : RAM) (n : Nat) : Stable v m (setup v m n) :=
  ((stableClear v m).store (by omega) (by omega)).store (by omega) (by omega)

theorem Stable.cursor {slot off left : Nat} (h : Stable v m a) (lo : 112 ≤ slot)
    (hi : slot ≤ 160) : Stable v m (cursor v a slot off left) :=
  (h.store (by omega) (by omega)).store (by omega) (by omega)

theorem Input.read (h : Input domain v m input) (same : Stable v m a)
    (i : Nat) (lt : i < input.size) :
    Mapped domain 1 (v 12 + i) ∧ readLE a 1 (v 12 + i) = Zstd.byteAt input i := by
  refine ⟨fun p lo hi => h.source p (by omega) (by omega),?_⟩
  have := h.stack
  rw [readLE,same _ (by omega),h.bytes i lt]
  simp [readLE]

theorem Input.addr (h : Input domain v m input) (i : Nat) (lt : i ≤ 184) :
    rv.plus (v 2) i = v 2 + i := by
  have := h.stack
  have := h.top
  exact Nat.mod_eq_of_lt (by omega)

theorem joined (input : ByteArray) (i : Nat) :
    rv.join (rv.left (Zstd.byteAt input (i+1)) 8) (Zstd.byteAt input i) =
      Zstd.little input i 2 := by
  have lo : Zstd.byteAt input i < 256 := UInt8.toNat_lt _
  have hi : Zstd.byteAt input (i+1) < 256 := UInt8.toNat_lt _
  change slli _ 8 ||| _ = _
  rw [slli,Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (show Zstd.byteAt input i < 2^8 from lo),Nat.shiftLeft_eq]
  simp only [Zstd.little]
  omega


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
