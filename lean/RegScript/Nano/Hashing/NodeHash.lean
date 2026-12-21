import RegScript.Nano.Hashing.HashRound
import RegScript.Nano.Walk.Equal
import RegScript.Nano.Bank.Codec

namespace RegScript.NanoBase.WalkHashOps
open OperandFrame ControlBranch CandidateProbe

theorem rowInput (w : Layout width m) (r : Layout Width Data) (f : Frame m) (xs : Bytes)
    (value : valueOf ((data w).inside r) f=xs) (fit : xs.length≤520)
    (pos : Nat) (in_ : pos<xs.length) (j : Fin 8) :
    (rowByte r pos j).read ((data w).get f)=xs[pos].toBitVec.getLsbD j.val := by
  have room : pos<520 := by omega
  have actual := WalkEqual.row_byte ((data w).inside r) f pos (value ▸ in_) j room
  simp only [value] at actual
  simpa [rowByte,WalkFields.payload,room,j.isLt,Source.read,Layout.get,Layout.inside] using actual.symm

theorem hashNode (w : Layout width m) (f : Frame m) (xs : Bytes)
    (value : valueOf ((data w).inside node) f=xs) (small : xs.length≤520) :
    ∃ g,eval (hash w 32 xs.length (rowByte node)) f=some g ∧ valueOf ((data w).inside node) g=Hash.sha256 xs ∧
      ∀ j,w.localPin j=none → g j=f j := by
  obtain ⟨g,ran,row,keep⟩ := hash_eq w 32 _ xs f (by decide) (rowInput w node f xs value small)
  have short : (Hash.sha256 xs).length≤32 := by simp
  rw [List.take_of_length_le short] at row
  refine ⟨g,ran,?_,?_⟩
  · rw [valueOf,row,BankProgram.decode_encode _ _ (by simp) (by simp)]
  · intro j off
    apply keep
    · change (w.localPin j).bind _=none;rw [off];rfl
    · change ((w.localPin j).bind _).bind _=none;rw [off];rfl

theorem doubleNode (w : Layout width m) (f : Frame m) (xs : Bytes)
    (value : valueOf ((data w).inside node) f=xs) (small : xs.length≤520) (next : Plan m) :
    ∃ g,eval ((hash w 32 xs.length (rowByte node)).seq ((hash w 32 32 (rowByte node)).seq next)) f=eval next g ∧
      valueOf ((data w).inside node) g=Hash.sha256 (Hash.sha256 xs) ∧ ∀ j,w.localPin j=none → g j=f j := by
  obtain ⟨mid,first,hashed,keep⟩ := hashNode w f xs value small
  obtain ⟨g,second,digest,kept⟩ := hashNode w mid (Hash.sha256 xs) hashed (by simp)
  rw [Hash.sha256_length] at second
  exact ⟨g,by simp only [eval,first,Option.bind_some,second],digest,fun j away => (kept j away).trans (keep j away)⟩

end RegScript.NanoBase.WalkHashOps
