import RegScript.CSource.Clang.Table

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace RegScript.CSource.Clang.Helpers

def memory := cPrograms! "memory.c" [
  "rs_take", "rs_byte", "rs_uleb32", "rs_compact", "read_cell",
  "rs_source", "rs_operand", "write_cell", "rs_write_value", "append_segment",
  "rs_segments", "rs_segment_list"]

check_clang_table memory 12 as memory_read

end RegScript.CSource.Clang.Helpers
