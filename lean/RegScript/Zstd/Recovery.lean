import Lean.Util.CollectAxioms
import RegScript.CSource.Clang.Import
import RegScript.ZstdABI

namespace RegScript.Zstd.Recovery
open CSource RestrictedC
open CSource.Clang (Imported)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def imports := cPrograms! "../p2mr-program-compression/z16.c" [
  "take", "le16", "le32", "floor_log2", "start_bits", "look", "field", "read_field",
  "build_fse", "read_fse", "read_weights", "read_huffman", "read_literals", "smaller",
  "copy_literals", "page_slot", "destination", "advance", "emit_literals", "copy_ends",
  "copy_match", "emit_paged_match", "sequence_table", "resolve_offset", "compressed_block",
  "read_prefix", "z16_size", "decode", "z16_decode", "z16_decode_p2", "z16_plan"]

def portable := cPrograms! "../p2mr-program-compression/z16.c" "-DZ16_FORCE_PORTABLE" ["floor_log2"]

/-- All memory calls, input sizes and word conversions must agree
with a single size_t choice throughout the decoder. -/
def expected (abi : SizeType) : List Tree :=
  let narrow := match abi with | .uint => true | _ => false
  [cursorTree zstdTake,le16Program.tree "le16",le32Program.tree "le32",
   Native.highBitTree builtinLog2,startProgram.tree,lookProgram.tree,fieldProgram.tree,
   readField.tree,buildProgram.tree,readProgram.tree buildProgram.capacity,
   weightsProgram.tree,huffmanProgram.tree narrow,zstdLiteralProgram.tree abi,
   smallerProgram.tree,copyProgram.tree narrow,RestrictedC.pageSlot.tree,destinationProgram.tree,
   advanceProgram.tree narrow,literalEnd.literalTree,copyEnds.tree narrow,copyMatch.tree narrow,
   pagedMatch.tree,tableProgram.tree,resolveProgram.tree,sequenceProgram.tree tableProgram,
   prefixProgram.tree narrow,sizeQuery.tree narrow,blockProgram.tree narrow,wholeEntry.tree narrow,
   visitEntry.tree narrow,planEntry.tree narrow]

def layout : { abi : SizeType // imports.map Imported.source = expected abi } := by
  first | exact ⟨.other,rfl⟩ | exact ⟨.word,rfl⟩ | exact ⟨.uint,rfl⟩

theorem recovered : imports.map Imported.tree = expected layout.val := by
  rw [← Imported.trees]
  exact layout.property

theorem portable_recovered :
    portable.map Imported.tree = [Native.highBitTree portableLog2] := by
  rw [← Imported.trees]
  rfl

open Lean in
run_cmd do
  for name in [``recovered, ``portable_recovered] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in decoder recovery"

end RegScript.Zstd.Recovery
