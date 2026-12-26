import Zstd.Paged.TablesState
import Zstd.Huffman.SequenceTables
import Zstd.Huffman.Sequence

/-! A repeat header consumes no bytes and selects the matching
    alphabet from the previous sequence state. Other modes are
    independent of previous tables and of the recent distances. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Tables

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

def project (stream : Zstd.SeqStream) : SequenceStart :=
  ⟨stream.input,⟨stream.tables.ll.toTable,stream.tables.of.toTable,stream.tables.ml.toTable⟩,
    stream.states.ll,stream.states.of,stream.states.ml,stream.left,stream.count⟩

private def read (prior : Option Zstd.SeqTable) (i mode : Nat) (input : ByteArray) :=
  (Zstd.seqTable Zstd.seqOps Zstd.bitRead input mode (Table.alphabet i) (Table.maxLog i)
    (Table.defaultLog i) (Table.defaultFreq i) prior).map fun (table,rest) => (table.toTable,rest)

def parse : Table.Parser := read none

private theorem parse_eq (prior : Zstd.SeqState) (i mode : Nat) (input : ByteArray) :
    Table.withPrior parse (previous prior) i mode input = read (previousAt prior i) i mode input := by
  unfold Table.withPrior previous
  cases previousAt prior i with
  | none => rfl
  | some t =>
    match mode with
    | 0 | 1 | 2 | 3 | _+4 => rfl

private def initial (prior : Zstd.SeqState) (input : ByteArray) (mode count : Nat) :
    Option SequenceStart := do
  let (tables,tail) ← readTables (Table.withPrior parse (previous prior)) mode input
  let left ← Zstd.startBits tail
  let (l,o,m,left) ← Zstd.three Zstd.bitRead tail left tables.ll.log tables.off.log tables.ml.log
  return ⟨tail,tables,l,o,m,left,count⟩

private theorem initial_eq (prior : Zstd.SeqState) (input : ByteArray) (mode count : Nat) :
    initial prior input mode count =
      readInitial (Table.withPrior parse (previous prior)) mode input count := by
  simp only [initial,readInitial,startStream,firstStates,Zstd.three,bind,pure,
    Option.map_bind,Option.bind_assoc,Option.map_some,Option.bind_some,Function.comp_def]

theorem projectHeader (input : ByteArray) (n limit : Nat) (prior : Zstd.SeqState)
    (fits : n ≤ limit) :
    (Zstd.seqHeader Zstd.seqOps Zstd.bitRead input n limit prior).map (Option.map project) =
      (Sequences.header input n limit).bind fun
      | none => some none
      | some (count,mode,tail) =>
          (readInitial (Table.withPrior parse (previous prior)) mode tail count).map some := by
  cases first : Zstd.le input 0 1 with
  | none =>
    simp only [Sequences.header,Zstd.seqHeader,guard,if_pos fits,first,bind,pure,Option.bind_some]
    rfl
  | some head =>
    by_cases zero : head = 0
    · subst head
      simp only [Sequences.header,Zstd.seqHeader,guard,if_pos fits,first,bind,pure,
        Option.bind_some,↓reduceIte]
      split <;> rfl
    simp only [← initial_eq,Zstd.seqHeader,Sequences.header,Sequences.introHeader,initial,
      readTables,parse_eq,read,Option.bind_map,guard,if_pos fits,first,if_neg zero,
      bind,pure,Option.bind_some,Option.map_bind,Option.bind_assoc,Option.map_some,Function.comp_def]
    rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Tables
