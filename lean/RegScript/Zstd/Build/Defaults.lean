import RegScript.Zstd.Build.Table
import RegScript.ZstdFseState

namespace RegScript.Zstd.BuildFse
open RestrictedC (SeqAlphabet SeqCode tableProgram)

def alphabet : SeqCode → SeqAlphabet
  | .ll => tableProgram.ll
  | .off => tableProgram.off
  | .ml => tableProgram.ml

def defaults (kind : SeqCode) :=
  (Native.distribution (alphabet kind).code).map Int16.toInt

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem defaults_valid (kind : SeqCode) :
    Valid (alphabet kind).defaultLog (defaults kind) ∧
    (defaults kind).length ≤ (alphabet kind).symbols ∧
    (alphabet kind).defaultLog ≤ (alphabet kind).maxLog := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try unfold Fits
  all_goals cases kind <;> decide +kernel

/-- Mode zero supplies the signed initializer for this alphabet.
The offset distribution has fewer frequencies than its alphabet.
No prior table or input byte is needed to construct the result. -/
theorem predefined (kind : SeqCode) (input : ByteArray) (prior : Option SeqTable)
    (initial : Array Nat) (room : 2^(alphabet kind).defaultLog ≤ initial.size) :
    let a := alphabet kind
    ∃ t : SeqTable,
      seqTable seqOps wordRead input 0 a.symbols a.maxLog a.defaultLog (defaults kind) prior =
        some (t,input) ∧
      invoke a.defaultLog (defaults kind) initial = some t.toTable ∧
      t.toTable.Valid a.symbols a.maxLog := by
  obtain ⟨valid,capacity,limit⟩ := defaults_valid kind
  obtain ⟨table,run,built⟩ := build_fse valid initial room
  rw [nativeBuildFse_eq] at built
  obtain ⟨log,entries⟩ := builtTableBound built
  refine ⟨⟨table,log,entries⟩,?_,run,?_⟩
  · simp only [seqTable,seqOps,seqBuild,buildChecked,
      Option.attach_eq_some (buildFse _ _) ⟨table,built⟩,bind,pure,Option.bind_some]
  · obtain ⟨small,size,rows⟩ := buildFse_valid built
    refine ⟨Nat.le_trans small limit,size,?_⟩
    intro row mem
    obtain ⟨symbol,bits,base⟩ := rows row mem
    exact ⟨Nat.lt_of_lt_of_le symbol capacity,bits,base⟩

end RegScript.Zstd.BuildFse
