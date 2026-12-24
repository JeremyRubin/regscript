import RegScript.Nano.Batch.Wire
import RegScript.Nano.Program.ScheduleToken

namespace RegScript.NanoBase.ScanInput
open ReleaseControl DirectoryBindings

/-- The scan uses the bank cursor counts, routine arities and absolute
starts supplied by the directory. Undeclared rows are private scratch. -/
structure Pins (n m : Nat) where
  program : Fin n → Fin 8 → Fin m
  banks : Word m
  routines : Word m
  cursors : Fin 64 → Word m
  arities : Fin 255 → Word m
  starts : Fin 255 → Word m
  mode : Fin m

structure Live (p : Pins n m) (f : Frame m) (d : Directory) : Prop where
  valid : BatchPolicy.Valid d
  banks : (PinnedWord.value p.banks f).toNat = d.banks.length
  routines : (PinnedWord.value p.routines f).toNat = d.routines.length
  cursors : ∀ i : Fin 64, ∀ b, d.banks[i.val]?=some b → (PinnedWord.value (p.cursors i) f).toNat = b.cursorCount
  arities : ∀ i : Fin 255, ∀ a, d.arities[i.val]?=some a → (PinnedWord.value (p.arities i) f).toNat = a
  starts : ∀ i : Fin 255, ∀ a, d.starts.2[i.val]?=some a → (PinnedWord.value (p.starts i) f).toNat = a

inductive Signal (m : Nat) where
  | literal (b : Bool)
  | pin (i : Fin m)
  | active (count : Word m) (index : Fin 255) (i : Fin m)
  | marker (count : Word m) (index : Fin 255) (definition : Fin m) (base target : Word m)

def Signal.read (f : Frame m) : Signal m → Bool
  | .literal b => b
  | .pin i => f i
  | .active count id i => if id.val<(PinnedWord.value count f).toNat then f i else false
  | .marker count id defn base target =>
    if id.val<(PinnedWord.value count f).toNat then
      f defn && decide ((PinnedWord.value base f).toNat≤(PinnedWord.value target f).toNat)
    else false

def writeBit (dst : Fin m) : Signal m → Body m
  | .literal b => .literal dst b
  | .pin i => copyBit dst i
  | .active count id i => DirectoryCode.greater count id.val (copyBit dst i) (.literal dst false) 32 (Nat.le_refl _)
  | .marker count id defn base target =>
    let test := ScheduleToken.compare target base (.literal dst false) (.literal dst true) 32 (Nat.le_refl _)
    DirectoryCode.greater count id.val (.branch defn test (.literal dst false)) (.literal dst false) 32 (Nat.le_refl _)

theorem bit_eq (p : Word m) (f : Frame m) (i : Fin 32) :
    f (p i)=(PinnedWord.value p f).toNat.testBit i.val :=
  (CandidateProbe.bits_at (fun j => f (p j)) i).symm

theorem writeBit_eq (dst : Fin m) (sig : Signal m) (f : Frame m) :
    run (writeBit dst sig) f = some (fun i => if i=dst then sig.read f else f i) := by
  cases sig with
  | literal b => rfl
  | pin j => exact copyBit_eq ..
  | active count id i =>
    rw [writeBit,DirectoryCode.greater_word _ _ (by omega : id.val<2^32),copyBit_eq]
    simp only [Signal.read]
    split <;> rfl
  | marker count id defn base target =>
    simp only [writeBit,DirectoryCode.greater_word _ _ (by omega : id.val<2^32),Signal.read]
    split
    · rw [run,ScheduleToken.compare_eq _ _ _ _ _ _ _ _ _ (bit_eq target f) (bit_eq base f),
        Nat.mod_eq_of_lt (PinnedWord.value target f).isLt,Nat.mod_eq_of_lt (PinnedWord.value base f).isLt]
      by_cases lt : (PinnedWord.value target f).toNat<(PinnedWord.value base f).toNat <;>
        cases h : f defn <;> simp only [lt,if_false,if_true,Bool.false_eq_true,Bool.false_and,Bool.true_and,decide_true,decide_false,show ((PinnedWord.value base f).toNat≤(PinnedWord.value target f).toNat) ↔
          ¬ (PinnedWord.value target f).toNat<(PinnedWord.value base f).toNat by omega,not_true_eq_false,not_false_eq_true] <;> rfl
    · rfl

def relabel (l : Layout m k) : Signal m → Signal k
  | .literal b => .literal b
  | .pin p => .pin (l.pin p)
  | .active count id i => .active (l.pin ∘ count) id (l.pin i)
  | .marker count id defn base target => .marker (l.pin ∘ count) id (l.pin defn) (l.pin ∘ base) (l.pin ∘ target)

theorem relabel_eq (l : Layout m k) (sig : Signal m) (f : Frame k) :
    (relabel l sig).read f = sig.read (l.get f) := by cases sig <;> rfl

end RegScript.NanoBase.ScanInput
