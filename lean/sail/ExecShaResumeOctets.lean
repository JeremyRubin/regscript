import ExecShaResumeParts

/-! Both result loops align the byte index for a word load, then complement its low two bits for a big-endian shift. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}

def lane (w : Words) : Nat → UInt32
  | 0 => w.a
  | 1 => w.b
  | 2 => w.c
  | 3 => w.d
  | 4 => w.e
  | 5 => w.f
  | 6 => w.g
  | 7 => w.h
  | _ => 0

theorem lane_stored (st : Words) (stored : Update.Stored m p st) (i : Nat) (bound : i < 8) :
    readLE m 4 (p+4 * i) = (lane st i).toNat := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stored.a
  · exact stored.b
  · exact stored.c
  · exact stored.d
  · exact stored.e
  · exact stored.f
  · exact stored.g
  · exact stored.h

def shiftBits (i : Nat) := 8 * (3 - i%4)

theorem laneByte (st : Words) (i : Nat) (bound : i < 32) :
    atByte (Sha256Frame.digestBytes st) i =
      (UInt8.ofNat ((lane st (i/4)).toNat >>> shiftBits i)).toNat := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem digestLength (st : Words) : (Sha256Frame.digestBytes st).length = 32 := by
  simp [Sha256Frame.digestBytes]

theorem indexes (i : Nat) (bound : i < 32) :
    rv.mask i (2^64-4) = 4*(i/4) ∧
    rv.mask (rv.xor (8 * i) (2^64-1)) 24 = shiftBits i :=
  (show ∀ j : Fin 32, rv.mask j.val (2^64-4) = 4*(j.val/4) ∧
    rv.mask (rv.xor (8*j.val) (2^64-1)) 24 = shiftBits j.val by decide +kernel) ⟨i,bound⟩

private theorem extract (x : UInt32) (s : Nat) (ok : s < 32) :
    rv.byte (rv.shift (rv.signed 32 x.toNat) s) =
      (UInt8.ofNat (x.toNat >>> s)).toNat := by
  have low := congrArg UInt32.toNat ((word.signed x.toNat).trans (word.ofWord x))
  change sx 32 x.toNat % 2^32 = x.toNat at low
  change sx 32 ((sx 32 x.toNat % 2^32) >>> (s%32)) % 256 = (x.toNat >>> s) % 256
  rw [low,Nat.mod_eq_of_lt ok]
  unfold sx
  split <;> omega

theorem readByte (st : Words) (stored : Update.Stored m p st) (i : Nat) (bound : i < 32) :
    ∃ x, readLE m 4 (p+rv.mask i (2^64-4)) = x ∧
      rv.byte (rv.shift (rv.signed 32 x) (rv.mask (rv.xor (8 * i) (2^64-1)) 24)) =
        atByte (Sha256Frame.digestBytes st) i := by
  obtain ⟨offset,count⟩ := indexes i bound
  rw [offset,count,laneByte st i bound]
  exact ⟨_,lane_stored st stored (i/4) (by omega),extract _ _ (by unfold shiftBits; omega)⟩

def writeOctets (m : RAM) (p : Nat) (xs : Bytes) : Nat → RAM
  | 0 => m
  | i+1 => storeLE (writeOctets m p xs i) 1 (p + i) (atByte xs i)

theorem writeOctets.keep {j : Nat} (away : j < p ∨ p+n ≤ j) :
    writeOctets m p xs n j = m j := by
  induction n with
  | zero => rfl
  | succ n ih => exact (store_outside _ _ _ _ _ (by omega)).trans (ih (by omega))

theorem writeOctets.get (inside : i < n) :
    readLE (writeOctets m p xs n) 1 (p + i) = atByte xs i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [writeOctets]
    by_cases last : i = n
    · subst i
      exact read_store _ _ _ _ (atByte_lt _ _)
    exact (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans (ih (by omega))

theorem writeOctets.borrow (room : p+xs.length < 2^64) (mapped : Mapped domain xs.length p) :
    SourceOp.Borrow domain (writeOctets m p xs xs.length) p xs := by
  refine ⟨room,mapped,?_⟩
  intro j b found
  rw [writeOctets.get (List.getElem?_eq_some_iff.mp found).choose,atByte,octet,found]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
