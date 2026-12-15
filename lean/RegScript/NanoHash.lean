import RegScript.Hash
import RegScript.NanoWord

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

end RegScript.NanoBase
