import RegScript.ZstdSource

/-! Interface and record layout of the decoder translation unit. The
model works with named fields and disjoint typed buffers. Their actual
byte offsets and the placement of padding are left to the C ABI. -/
namespace RegScript.Zstd.Native

def window := z16Enum! "P2_WINDOW"
def page := z16Enum! "PAGE"
def slots := z16Enum! "SLOTS"
def maximum := z16Enum! "MAX_BYTES"

theorem limits : window = 16384 ∧ page = 2048 ∧ slots = 64 ∧ maximum = 4000000 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem interface_source : z16Interface! =
    (["LL", "OF", "ML"], "void (*)(void *, size_t, const uint8_t *, size_t)") := rfl

theorem Z16Entry_source : cStruct! "../p2mr-program-compression/z16.c" "Z16Entry" =
    [("base", "uint16_t"), ("symbol", "uint8_t"), ("bits", "uint8_t")] := rfl

theorem Z16Workspace_source : cStruct! "../p2mr-program-compression/z16.c" "Z16Workspace" =
    [("lengths", "Z16Entry[512]"), ("offsets", "Z16Entry[256]"),
     ("matches", "Z16Entry[512]"), ("huffman", "uint16_t[2048]")] := rfl

theorem Frame_source : cStruct! "../p2mr-program-compression/z16.c" "Frame" =
    [("work", "Z16Workspace *"), ("huff_log", "unsigned int"), ("log", "unsigned int[3]"),
     ("recent", "unsigned int[3]"), ("have_sequences", "_Bool")] := rfl

theorem Input_source : cStruct! "../p2mr-program-compression/z16.c" "Input" =
    [("p", "const uint8_t *"), ("n", "size_t")] := rfl

theorem Output_source : cStruct! "../p2mr-program-compression/z16.c" "Output" =
    [("base", "uint8_t *"), ("pos", "unsigned int"), ("size", "unsigned int"),
     ("tape", "const uint8_t *"), ("owner", "uint16_t[64]"), ("current", "uint8_t *"),
     ("visit", "Z16Page"), ("arg", "void *"), ("last_use", "uint16_t *")] := rfl

theorem Literals_source : cStruct! "../p2mr-program-compression/z16.c" "Literals" =
    [("plain", "const uint8_t *"), ("kind", "unsigned int"), ("left", "unsigned int"),
     ("streams", "Bits[4]"), ("stream", "unsigned int"), ("segment", "unsigned int"),
     ("available", "unsigned int")] := rfl

theorem Header_source : cStruct! "../p2mr-program-compression/z16.c" "Header" =
    [("in", "Input"), ("bits", "unsigned int"), ("available", "unsigned int")] := rfl

theorem Bits_source : cStruct! "../p2mr-program-compression/z16.c" "Bits" =
    [("base", "const uint8_t *"), ("left", "unsigned int")] := rfl

end RegScript.Zstd.Native
