import RegScript.CSource.Physical.Digests
import RegScript.CSource.Physical.Transfer

namespace RegScript.CSource.ResidentRegisters
open VM CellWrite DeclaredBanks BankStorage Sighash

variable {bankBytes : Nat} {t : Table} {a : Arena}

/-- The register writer sees the row in place. Return the register
file after detaching the machine's digest array. -/
def File.receiveDigest (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (a : Arena)
    (r : Register) (c : Cache) (i : Fin 7) : File :=
  let input := (f.argument c.image).withBanks b bankBytes a
  let written := input.receive providers r (digestSpan i) (f.digest_row b bankBytes a c i).1
    (by simp [digestSpan,digest_width])
  written.releaseArgument f

theorem File.receive_digest (f : File) (b : BatchCursor.Storage) (r : Register)
    (c : Cache) (i : Fin 7) (size : (c.slots i).val.length ≤ 520) :
    f.receiveDigest b bankBytes a r c i = f.computed b bankBytes a r (c.slots i).val size := by
  obtain ⟨valid,read⟩ := f.digest_row b bankBytes a c i
  have eq := (f.argument c.image).receive_computed b r (digestSpan i) valid
    (by simp [digestSpan,digest_width]) (by rwa [read])
  simp only [read] at eq
  refine (congrArg (fun x : File => x.releaseArgument f) eq).trans ?_
  rw [File.computed_eq,File.computed_eq]
  apply File.ext
  simp only [File.releaseArgument,File.withBanks,File.shared,File.write,File.put,File.argument,
    argumentMemory,inlineWrite,temporary,Memory.setLength,Memory.mk.injEq]
  refine ⟨?_,?_,by trivial,by trivial⟩
  · funext k
    by_cases h : k = 2 <;> simp [h]
  · funext p
    by_cases h : p.block = 2 <;> simp [h,memmove,Pointer.add]

/-- Use the same row pointer for the implicit push. The slot header
and payload stores all stay in the bank allocation. -/
def File.storeDigest (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (a : Arena)
    (d : Descriptor) (forward : Nat) (c : Cache) (i : Fin 7) : Arena :=
  let origin := b.origin.add (4*b.slots)
  let m := (f.argument c.image).shared b bankBytes a
  let next := BankMemmove.copy m.byte (origin.add (slotStart d forward)) d.shape (digestPtr i) program.width
  fun k => if k < bankBytes then BankMemmove.arena next origin k else a k

theorem File.store_digest (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000)
    {d : Descriptor} (member : d ∈ t.banks) {forward : Nat} (live : forward ≤ d.shape.capacity)
    (c : Cache) (i : Fin 7) (size : (c.slots i).val.length ≤ d.shape.width) :
    f.storeDigest b bankBytes t.arena d forward c i =
      f.store b bankBytes t.arena d forward (c.slots i).val := by
  let input := f.argument c.image
  have small : program.width ≤ d.shape.width := by rwa [digest_width,← (c.slots i).property]
  have copy := input.store_pointer b valid fits bound member live (digestPtr i) program.width small
    (fun _ => BankMemmove.separate_allocation _ _ _ (by
      rcases b.separated with h | h <;> simp [h,digestPtr,Pointer.add]))
  have read : readBytes (input.shared b bankBytes t.arena).byte (digestPtr i) program.width =
      (c.slots i).val := (f.digest_row b bankBytes t.arena c i).2
  have staged := (input.store_eq b valid fits bound member live size).trans
    (f.store_eq b valid fits bound member live size).symm
  dsimp only at copy
  rw [read,staged] at copy
  funext k
  unfold File.storeDigest
  rw [copy]
  split
  · rename_i inside
    simpa [BankMemmove.arena,Pointer.add] using slot_byte (b := b) (start := k) (i := 0)
      input (f.store b bankBytes t.arena d forward (c.slots i).val) (by omega : k+0 < bankBytes)
  · rename_i outside
    simp only [File.store,if_neg outside]

end RegScript.CSource.ResidentRegisters
