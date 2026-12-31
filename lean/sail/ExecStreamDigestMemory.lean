import ExecStreamDigestCode
import ExecPolicyWriteWordBytes
import ExecSegmentDescriptors
import RegScript.Extensions.StreamingSha
import Link.ServiceCall

/-! Framing builds two descriptors for each expanded element. The
  first points at the local eight-byte little-endian length and the
  second retains the original pointer, even for an empty element. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

noncomputable section

open Verifier SegmentOp

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel sp ptr i n p table : Nat} {svc : Link.Services} {x : Bytes} {parts : List Bytes}
  {framed : Bool}

namespace Digest

open PolicyOp.WriteWord (storeBytes)

def pairs : List Bytes → List Bytes
  | [] => []
  | x::xs => ReleaseWords.word x.length :: x :: pairs xs

theorem pairs.length (xs : List Bytes) : (pairs xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pairs, ih, Nat.mul_succ, Nat.add_assoc]

theorem pairs.flatten (xs : List Bytes) :
    (pairs xs).flatten = (Extensions.StreamingSha.frameParts xs).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pairs, ih, Extensions.StreamingSha.frameParts, List.append_assoc]

def Names (sp : Nat) (p len : Nat) := p+len ≤ sp ∨ sp+3800 ≤ p

def Safe (sp : Nat) (p len : Nat) := p+len ≤ sp+17 ∨ sp+49 ≤ p

def Writes (sp i : Nat) (a m : RAM) :=
  ∀ k, (k < sp+1240+32 * i ∨ sp+3288 ≤ k) → (k < sp+3288+8 * i ∨ sp+3800 ≤ k) → a k = m k

def descriptors (m : RAM) (ptr len p n : Nat) :=
  let a := storeLE (storeLE m 8 ptr len) 8 (ptr+8) 8
  storeLE (storeLE a 8 (ptr+16) p) 8 (ptr+24) n

def high (m : RAM) (len n : Nat) :=
  let a := storeLE m 1 (len+4) ((n >>> 32) % 256)
  let a := storeLE a 1 (len+5) ((n >>> 40) % 256)
  let a := storeLE a 1 (len+6) ((n >>> 48) % 256)
  storeLE a 1 (len+7) ((n >>> 56) % 256)

/-- The linked stores to the two descriptors intervene between the
    low and high halves of the length word. -/
def written (m : RAM) (ptr len p n : Nat) :=
  high (descriptors (storeBytes m len n 4) ptr len p n) len n

variable {k len : Nat}

theorem descriptors.keep (away : k < ptr ∨ ptr+32 ≤ k) :
    descriptors m ptr len p n k = m k := by
  unfold descriptors
  iterate 4 rw [store_outside _ _ _ _ _ (by omega)]

theorem high.keep (away : k < len+4 ∨ len+8 ≤ k) : high m len n k = m k := by
  unfold high
  iterate 4 rw [store_outside _ _ _ _ _ (by omega)]

theorem written.keep (row : k < ptr ∨ ptr+32 ≤ k) (word : k < len ∨ len+8 ≤ k) :
    written m ptr len p n k = m k := by
  rw [written, high.keep (by omega), descriptors.keep row, storeBytes.keep (by omega)]

private theorem high.same (eq : a k = m k) : high a len n k = high m len n k := by
  simp only [high, storeLE, eq]

theorem written.word (room : len+8 < 2^64) (mapped : Mapped domain 8 len)
    (apart : ptr+32 ≤ len) :
    SourceOp.Borrow domain (written m ptr len p n) len (ReleaseWords.word n) := by
  apply (storeBytes.value (m := m) room mapped).keep
  intro i lo hi
  exact high.same (len := len) (n := n) (descriptors.keep (by omega))

private theorem descriptors.read (endPtr : ptr+32 ≤ len) (fits : len < 2^64)
    (data : p < 2^64) (size : n < 2^64) :
    let a := written m ptr len p n
    readLE a 8 ptr = len ∧ readLE a 8 (ptr+8) = 8 ∧
      readLE a 8 (ptr+16) = p ∧ readLE a 8 (ptr+24) = n := by
  simp only [written, descriptors]
  constructor
  · refine (read_same _ _ (fun i lo hi => high.keep (by omega))).trans ?_
    iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits
  constructor
  · refine (read_same _ _ (fun i lo hi => high.keep (by omega))).trans ?_
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  constructor
  · refine (read_same _ _ (fun i lo hi => high.keep (by omega))).trans ?_
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ data
  exact (read_same _ _ fun i lo hi => high.keep (by omega)).trans (read_store _ _ _ _ size)

theorem written.pair (stack : Mapped domain 3800 sp) (room : sp+3800 < 2^64)
    (small : i < 64) (source : SourceOp.Borrow domain m p x)
    (bound : x.length ≤ 520) (apart : Names sp p x.length)
    (later : Writes sp (i+1) a
      (written m (sp+1240+32 * i) (sp+3288+8 * i) p x.length)) :
    Descriptors domain a (sp+1240+32 * i) [ReleaseWords.word x.length, x] (Safe sp) := by
  let len := sp+3288+8 * i
  let dst := sp+1240+32 * i
  have := source.room
  obtain ⟨first, width, second, size⟩ :=
    descriptors.read (m := m) (ptr := dst) (len := len) (p := p) (n := x.length)
      (by unfold dst len; omega) (by unfold len; omega) (by omega) (by omega)
  have fields (j : Nat) (fit : j+8 ≤ 32) :
      readLE a 8 (dst+j) = readLE (written m dst len p x.length) 8 (dst+j) :=
    read_same _ _ (fun k lo hi => later k (by unfold dst at lo hi; omega) (by unfold dst at lo hi; omega))
  have bytes := written.word (m := m) (ptr := dst) (len := len) (p := p) (n := x.length)
    (domain := domain) (by unfold len; omega) (fun k lo hi => stack k (by unfold len at lo; omega)
      (by unfold len at hi; omega)) (by unfold dst len; omega)
  have wordSize : (ReleaseWords.word x.length).length = 8 := by simp [ReleaseWords.word]
  unfold Names at apart
  intro j bs found
  match j with
  | 0 =>
    cases found
    refine ⟨len, (fields 0 (by decide)).trans first,
      (fields 8 (by decide)).trans (width.trans wordSize.symm), bytes.keep ?_, by omega, ?_⟩
    · intro k lo hi
      unfold len at lo hi
      exact later k (by omega) (by omega)
    exact .inr (by unfold len; omega)
  | 1 =>
    cases found
    refine ⟨p, (fields 16 (by decide)).trans second, (fields 24 (by decide)).trans size,
      source.keep ?_, bound, by unfold Safe; omega⟩
    intro k lo hi
    exact (later k (by omega) (by omega)).trans (written.keep (by omega) (by omega))
  | _+2 => simp at found

end Digest

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
