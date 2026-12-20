import Lean.Util.CollectAxioms
import RegScript.CSource.Clang.Canonical
import RegScript.CSource.Clang.Import
import RegScript.WalkPrograms
import RegScript.BatchPrograms
import RegScript.StackPrograms
import RegScript.RoutinePrograms
import RegScript.HashPrograms
import RegScript.PolicyPrograms
import RegScript.ValuePrograms
import RegScript.WorkspacePrograms

/-! Reconstruct the release IR from Clang, then compare it directly
with the generator programs in the same order. Keep this file next
to the other Clang imports so they share the translation unit paths. -/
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

def generators := Walk.programs ++ Batch.programs ++ Routine.programs ++ Workspace.programs ++
  Stack.programs ++ Value.programs ++ Policy.programs ++ Hash.programs

private theorem project (xs : List Imported) :
    xs.map Imported.source = (xs.map Imported.program).map (fun p => p.tree false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,List.map_cons,x.projected,ih]

/-- A single LP64 word ABI must account for all recovered bodies.
Each imported body independently carries the reverse tree equality. -/
theorem recovered : ∃ abi,
    imports.map Imported.program = generators.map (Canonical.program abi) ∧
    imports.map Imported.source = (generators.map (Canonical.program abi)).map (fun p => p.tree false) := by
  have matched : ∃ abi, imports.map Imported.program = generators.map (Canonical.program abi) := by
    first | exact ⟨.ullong,rfl⟩ | exact ⟨.ulong,rfl⟩
  obtain ⟨abi,h⟩ := matched
  exact ⟨abi,h,by rw [project,h]⟩

open Lean in
run_cmd do
  for ax in ← collectAxioms ``recovered do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in verifier recovery"

end RegScript.CSource.Clang.Release
