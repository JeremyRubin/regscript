import RegScript.CSource.Clang.Import

namespace RegScript.CSource.Clang.Release

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def programReader := cPrograms! "verify.c" [
  "rs_peek", "rs_next", "rs_reader_at", "rs_program_position", "rs_program_range", "rs_resume"]

def walk := cPrograms! "verify.c" [
  "skip_vector", "scan_base", "packed_policy",
  "scan_policy", "enter_repeat", "enter_branch", "next_repeat",
  "scan_deque_op", "walk_header", "start_walk", "rs_walk_step", "walk", "rs_directory_header",
  "rs_reserve_transaction", "verify_input", "rs_verify", "rs_verify_pooled",
  "packed_constant", "packed_control", "packed_instruction", "packed_unary"]

def batch := cPrograms! "verify.c" [
  "call_deque_routine", "batch_argument", "rs_batch_visit", "run_deque_main",
  "scan_deque_routine", "deque_layout", "rs_directory_ranges", "run_deque_program"] ++
  cPrograms! "pages.c" ["rs_page_read", "rs_scan_decoded"]

def stack := cPrograms! "memory.c" [
  "rs_cursor"]

def hash := cPrograms! "hash.c" [
  "total_length", "digest", "hash_vector", "read_integer", "put_be", "digest_chain",
  "chain", "path", "rs_hash_op"]

def policy := cPrograms! "policy.c" [
  "script_number", "encode_script_number", "put_bool", "read_unsigned", "encode_unsigned",
  "write_word", "word_boundary", "product_high", "numeric_operand", "arithmetic", "truth",
  "byteop", "load_curve", "schnorr", "timelock", "rs_policy_op", "rs_packed_product", "rs_packed_alu", "rs_accumulate"]

def value := cPrograms! "values.c" [
  "field", "digits", "write_uint", "read_uint", "join_bits", "join",
  "verify_equal", "sighash", "rs_base_op", "rs_packed_slice", "reduce_bytes",
  "rs_slice_fields", "rs_hash_fields", "rs_equality_field"]

def workspace := cPrograms! "workspace.c" [
  "rs_workspace_alloc", "rs_workspace_create_memory",
  "rs_workspace_finish", "rs_workspace_destroy", "rs_workspace_error"]

def imports := programReader ++ walk ++ batch ++ workspace ++ stack ++ value ++ policy ++ hash

end RegScript.CSource.Clang.Release
