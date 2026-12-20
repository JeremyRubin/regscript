import Lean.Util.CollectAxioms
import RegScript.CSource.Clang.Import
import RegScript.Verifier.Projection

/-! Reconstruct the release IR from Clang, then compare it directly
with the generator programs in the same order. -/
namespace RegScript.CSource.Clang.Release
open RestrictedC.Verifier

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def walk := cPrograms! "verify.c" [
  "skip_vector", "scan_base", "requires_zero_destination", "is_deque_policy_marker",
  "scan_policy", "signature_site", "enter_repeat", "enter_branch", "next_repeat",
  "scan_deque_op", "walk_header", "start_walk", "walk_step", "walk", "read_deque_header",
  "rs_reserve_transaction", "verify_input", "rs_verify", "rs_verify_pooled"]

def batch := cPrograms! "verify.c" [
  "call_deque_routine", "batch_argument", "batch_visit", "deque_batch",
  "scan_deque_routine", "deque_layout", "deque_definitions", "run_deque_program"]

def stack := cPrograms! "memory.c" [
  "alloc_cell", "release_cell", "rs_alt_push", "rs_alt_pop", "rs_stack_at"]

def routine := cPrograms! "verify.c" [
  "scan_routine", "append_result", "earlier_result", "invoke_routine", "run_schedule",
  "run_routines"]

def hash := cPrograms! "hash.c" [
  "total_length", "digest", "hash_vector", "read_integer", "put_be", "digest_chain",
  "chain", "path", "rs_hash_op", "rs_policy_hash"]

def policy := cPrograms! "policy.c" [
  "script_number", "encode_script_number", "put_bool", "read_unsigned", "encode_unsigned",
  "write_word", "word_boundary", "product_high", "numeric_operand", "arithmetic", "truth",
  "byteop", "load_curve", "schnorr", "timelock", "rs_policy_op"]

def value := cPrograms! "values.c" [
  "field", "slice", "digits", "write_uint", "read_uint", "join_bits", "join", "sum_abs",
  "verify_equal", "sighash", "rs_base_op"]

def workspace := cPrograms! "workspace.c" [
  "rs_workspace_alloc", "rs_workspace_create_memory", "rs_overflow_data",
  "rs_workspace_finish", "rs_workspace_destroy", "rs_workspace_error"]

def imports := walk ++ batch ++ routine ++ workspace ++ stack ++ value ++ policy ++ hash

/-- Keep the checked ABI witness available for comparison with Zstd. -/
def layout : { abi : WordABI //
    imports.map Imported.program = generators.map (Canonical.program abi) } := by
  first | exact ⟨.ullong,rfl⟩ | exact ⟨.ulong,rfl⟩

/-- The same ABI must explain the normalized records and the typed trees
of the original generators, before normalization. -/
theorem recovered :
    imports.map Imported.program = generators.map (Canonical.program layout.val) ∧
    imports.map Imported.source = generators.map (fun p => p.tree false layout.val) := by
  refine ⟨layout.property, ?_⟩
  calc
    _ = (imports.map Imported.program).map (fun p => p.tree false) :=
      Imported.plain imports (by rfl)
    _ = (generators.map (Canonical.program layout.val)).map (fun p => p.tree false) :=
      congrArg (List.map fun p : Program => p.tree false) layout.property
    _ = _ := normalize_preserves_trees layout.val

open Lean in
run_cmd do
  for ax in ← collectAxioms ``recovered do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in verifier recovery"

end RegScript.CSource.Clang.Release
