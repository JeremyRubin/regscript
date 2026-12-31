import RegScript.Hash
import RegScript.Nano.Values.Word

namespace RegScript.NanoBase

@[macro_inline] def words : Hash.RoundWords := ⟨add32, xor32, choose32, majority32⟩

theorem words_eq : words = Hash.nativeWords := by
  unfold words Hash.nativeWords
  congr 1
  · exact funext fun a => funext (add32_eq a)
  · exact funext fun a => funext (xor32_eq a)
  · exact funext fun a => funext fun b => funext (choose32_eq a b)
  · exact funext fun a => funext fun b => funext (majority32_eq a b)

def sha256 := Hash.sha256With words

theorem sha256_eq : sha256 = Hash.sha256 := by rw [sha256, words_eq]; rfl

def sha1 := Hash.sha1With words

theorem sha1_eq : sha1 = Hash.sha1 := by rw [sha1, words_eq]; rfl

private def or32 (x y : UInt32) := nand32 (nand32 x x) (nand32 y y)

private def ripemdF (r : Nat) (b c d : UInt32) : UInt32 :=
  match r with
  | 0 => xor32 (xor32 b c) d
  | 1 => choose32 b c d
  | 2 => xor32 (or32 b (nand32 c c)) d
  | 3 => choose32 d b c
  | _ => xor32 b (or32 c (nand32 d d))

private theorem ripemdF_eq : ripemdF = Hash.ripemdF := by
  funext r b c d
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases r with _|(_|(_|(_|r))) <;>
    simp [ripemdF, Hash.ripemdF, choose32_eq, xor32_eq, or32, nand32, hi] <;>
    cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> simp

def ripemd160 := Hash.ripemd160With words ripemdF

theorem ripemd160_eq : ripemd160 = Hash.ripemd160 := by rw [ripemd160, words_eq, ripemdF_eq]; rfl

end RegScript.NanoBase
