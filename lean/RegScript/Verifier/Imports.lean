import RegScript.CSource.Clang.Import

namespace RegScript.CSource.Clang.Release

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def walk := cPrograms! "verify.c" [
  "skip_vector", "scan_base", "requires_zero_destination", "packed_policy",
  "scan_policy", "enter_repeat", "enter_branch", "next_repeat",
  "scan_deque_op", "walk_header", "start_walk", "walk_step", "walk", "rs_directory_header",
  "rs_reserve_transaction", "verify_input", "rs_verify", "rs_verify_pooled",
  "packed_constant", "packed_control", "packed_instruction"]

def batch := cPrograms! "verify.c" [
  "call_deque_routine", "batch_argument", "batch_visit", "run_deque_main",
  "scan_deque_routine", "deque_layout", "rs_directory_ranges", "run_deque_program"]

def stack := cPrograms! "memory.c" [
  "alloc_cell", "release_cell", "rs_alt_push", "rs_alt_pop", "rs_stack_at", "rs_cursor"]

def routine := cPrograms! "verify.c" [
  "scan_routine", "append_result", "earlier_result", "invoke_routine", "run_schedule",
  "run_routines"]

def hash := cPrograms! "hash.c" [
  "total_length", "digest", "hash_vector", "read_integer", "put_be", "digest_chain",
  "chain", "path", "rs_hash_op", "rs_policy_hash"]

def policy := cPrograms! "policy.c" [
  "script_number", "encode_script_number", "put_bool", "read_unsigned", "encode_unsigned",
  "write_word", "word_boundary", "product_high", "numeric_operand", "arithmetic", "truth",
  "byteop", "load_curve", "schnorr", "timelock", "rs_policy_op", "rs_packed_product", "rs_accumulate"]

def value := cPrograms! "values.c" [
  "field", "slice", "digits", "write_uint", "read_uint", "join_bits", "join", "sum_abs",
  "verify_equal", "sighash", "rs_base_op", "rs_packed_slice", "reduce_bytes",
  "rs_slice_fields", "rs_hash_fields", "rs_equality_field"]

def workspace := cPrograms! "workspace.c" [
  "rs_workspace_alloc", "rs_workspace_create_memory", "rs_overflow_data",
  "rs_workspace_finish", "rs_workspace_destroy", "rs_workspace_error"]

def imports := walk ++ batch ++ routine ++ workspace ++ stack ++ value ++ policy ++ hash

end RegScript.CSource.Clang.Release
