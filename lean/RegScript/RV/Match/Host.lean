import RegScript.RV.Match.Copy
import RegScript.ZstdReplayCopy

namespace RegScript.RVPagedMatch
open RV64 Zstd FourHNative

/-- Evaluate the standard memcpy memory contract at the actual register
arguments. This models one external operation, without running libc or
resuming the linked caller. -/
def HostCopy (t : Trace) (mem : RAM) (base capacity pos dist width : Nat)
    (slot : Nat → Nat) (initial bytes : RAM) : Prop :=
  ∃ args, t = .tail 0x12000 args ∧
    let after := copyBytes mem (args 11) (args 10) (args 12)
    let logical := copyBytes bytes (pos-dist) pos width
    (∀ i < capacity, after (base+i) =
      Physical.replay slot initial logical (pos+width) i) ∧
    ∀ p, p < base ∨ base+capacity ≤ p → after p = mem p

/-- The range and read premises refer to RAM at the host boundary.
The logical copy uses the original history, including for a prefix
shorter than the full match distance. -/
theorem host_copy {t : Trace} {mem initial bytes : RAM} {slot : Nat → Nat}
    {caller : Registers} {f out remain base capacity src pos dist n : Nat}
    (request : CopyRequest caller f out remain (base + Physical.address slot pos) src dist n t)
    (inside : pos%2048 + copyWidth dist n ≤ 2048)
    (room : base + Physical.address slot pos + copyWidth dist n ≤ base+capacity)
    (buffer : ∀ i < capacity, mem (base+i) = Physical.replay slot initial bytes pos i)
    (reads : ∀ i < copyWidth dist n, mem (src+i) = bytes (pos-dist+i)) :
    HostCopy t mem base capacity pos dist (copyWidth dist n) slot initial bytes := by
  cases t <;> try contradiction
  rename_i target args
  obtain ⟨rfl, toPtr, fromPtr, count, _⟩ := request
  refine ⟨args, rfl, ?_⟩
  dsimp only
  rw [toPtr, fromPtr, count]
  constructor
  · intro i hi
    rw [Physical.copy_replay slot initial bytes (dist := dist) inside]
    unfold copyBytes
    split
    · next within =>
      rw [if_pos (by omega), show base+i-(base+Physical.address slot pos) =
        i-Physical.address slot pos by omega]
      exact reads _ (by omega)
    · next outside =>
      rw [if_neg (by omega)]
      exact buffer i hi
  · intro p away
    exact if_neg (by omega)

end RegScript.RVPagedMatch
