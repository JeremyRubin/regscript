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

-- Filtering for an individual enum member loses the order of implicit
-- discriminants. Check the contiguous declaration as printed by Clang.
local elab "z16Interface!" : term => do
  let file := System.FilePath.mk (← Lean.getFileName)
  let path := file.parent.get! / ".." / ".." / "p2mr-program-compression" / "z16.c"
  let clang := (← IO.getEnv "REGSCRIPT_CLANG").getD "/usr/bin/clang"
  let r ← IO.Process.output {
    cmd := clang
    env := #[("DYLD_LIBRARY_PATH", none), ("DYLD_FALLBACK_LIBRARY_PATH", none)]
    args := #["-std=c11", "-D_FORTIFY_SOURCE=0", "-fsyntax-only", "-Xclang", "-ast-print", path.toString]}
  unless r.exitCode == 0 do throwError "Clang failed to import z16.c: {r.stderr}"
  let enumDecl := "enum {\n    LL,\n    OF,\n    ML\n};"
  let visitor := "typedef void (*Z16Page)(void *, size_t, const uint8_t *, size_t);"
  return Lean.toExpr (r.stdout.contains enumDecl && r.stdout.contains visitor)

theorem interface_source : z16Interface! = true := rfl

theorem Z16Entry_source : z16Function! "Z16Entry" =
"struct {
    uint16_t base;
    uint8_t symbol;
    uint8_t bits;
}" := rfl

theorem Z16Workspace_source : z16Function! "Z16Workspace" =
"struct {
    Z16Entry lengths[512];
    Z16Entry offsets[256];
    Z16Entry matches[512];
    uint16_t huffman[2048];
}" := rfl

theorem Frame_source : z16Function! "Frame" =
"struct {
    Z16Workspace *work;
    unsigned int huff_log;
    unsigned int log[3];
    unsigned int recent[3];
    _Bool have_sequences;
}" := rfl

theorem Input_source : z16Function! "Input" =
"struct {
    const uint8_t *p;
    size_t n;
}" := rfl

theorem Output_source : z16Function! "Output" =
"struct {
    uint8_t *base;
    unsigned int pos;
    unsigned int size;
    const uint8_t *tape;
    uint16_t owner[64];
    uint8_t *current;
    Z16Page visit;
    void *arg;
    uint16_t *last_use;
}" := rfl

theorem Literals_source : z16Function! "Literals" =
"struct {
    const uint8_t *plain;
    unsigned int kind;
    unsigned int left;
    Bits streams[4];
    unsigned int stream;
    unsigned int segment;
    unsigned int available;
}" := rfl

theorem Header_source : z16Function! "Header" =
"struct {
    Input in;
    unsigned int bits;
    unsigned int available;
}" := rfl

theorem Bits_source : z16Function! "Bits" =
"struct {
    const uint8_t *base;
    unsigned int left;
}" := rfl

end RegScript.Zstd.Native
