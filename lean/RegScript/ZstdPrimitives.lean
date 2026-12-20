import RegScript.CSource.Memory.Cursor
import RegScript.HighBit
import RegScript.WordBitTrees
import RegScript.WordTrees
import RegScript.ZstdLayout
import RegScript.ZstdWord

/-! Logical spans for z16.c. A span consists of a backed byte array
and a cursor. No pointer into a temporary allocation escapes a call. -/
namespace RegScript.Zstd.Native

open RestrictedC

def importedTake := cTree! "../p2mr-program-compression/z16.c" "take" ["-D_FORTIFY_SOURCE=0"]

theorem take_source : CSource.Cursor.read .input importedTake = some zstdTake :=
  (CSource.Cursor.read_iff ..).mpr rfl

def inputOps := (CSource.Cursor.read .input importedTake).get (by rw [take_source]; rfl)

theorem input_ops : inputOps = zstdTake := Option.some.inj ((Option.some_get _).trans take_source)

theorem le16_source :
    cTree! "../p2mr-program-compression/z16.c" "le16" ["-D_FORTIFY_SOURCE=0"] =
      le16Program.tree "le16" := rfl

theorem le32_source :
    cTree! "../p2mr-program-compression/z16.c" "le32" ["-D_FORTIFY_SOURCE=0"] =
      le32Program.tree "le32" := rfl

/-- Check the preprocessed body including the types of the builtin,
its argument and the two operands of the unsigned subtraction. -/
private def highBitTree (program : HighBit) : CSource.Tree :=
  let x := CSource.Tree.node "DeclRefExpr ParmVarDecl x:uint32_t" []
  let n := CSource.Tree.node "DeclRefExpr VarDecl n:unsigned int" []
  let body : List CSource.Tree := match program with
    | .subClz top =>
      [.node "ReturnStmt" [
        .node "BinaryOperator -:unsigned int" [
          .node s!"IntegerLiteral {top}:unsigned int" [],
          .node "CStyleCastExpr IntegralCast:unsigned int" [
            .node "CallExpr:int" [
              .node "ImplicitCastExpr BuiltinFnToFnPtr:int (*)(unsigned int)" [
                .node "DeclRefExpr FunctionDecl __builtin_clz:<builtin fn type>" []],
              .node "ImplicitCastExpr LValueToRValue:uint32_t" [x]]]]]]
    | .countShifts initial amount =>
      [.node "DeclStmt" [
        .node "VarDecl n:unsigned int" [
          .node "ImplicitCastExpr IntegralCast:unsigned int" [
            .node s!"IntegerLiteral {initial}:int" []]]],
       .node "WhileStmt" [
         .node "CompoundAssignOperator >>=:uint32_t" [x, .node s!"IntegerLiteral {amount}:int" []],
         .node "UnaryOperator ++:unsigned int" [n]],
       .node "ReturnStmt" [.node "ImplicitCastExpr LValueToRValue:unsigned int" [n]]]
  .node "FunctionDecl static floor_log2:unsigned int (uint32_t)" [
    .node "ParmVarDecl x:uint32_t" [], .node "CompoundStmt" body]

theorem floor_log2_source :
    cTree! "../p2mr-program-compression/z16.c" "floor_log2" ["-D_FORTIFY_SOURCE=0"] =
      highBitTree builtinLog2 := rfl

theorem portable_floor_log2_source :
    cTree! "../p2mr-program-compression/z16.c" "floor_log2"
      ["-D_FORTIFY_SOURCE=0", "-DZ16_FORCE_PORTABLE"] =
        highBitTree portableLog2 := rfl

theorem start_bits_source :
    cTree! "../p2mr-program-compression/z16.c" "start_bits" ["-D_FORTIFY_SOURCE=0"] =
      startProgram.tree := rfl

theorem smaller_source :
    cTree! "../p2mr-program-compression/z16.c" "smaller" ["-D_FORTIFY_SOURCE=0"] =
      smallerProgram.tree := rfl

/-- Keep the remaining byte count observable even when the caller
only needs the pointer and the next position. -/
@[simp] theorem take_cursor (pos left n : Nat) :
    runInput n inputOps pos left none =
      if n > left then none else some (pos, pos+n, left-n) := by
  simp [input_ops, runInput, zstdTake]

def take (input : ByteArray) (pos n : Nat) : Option (ByteArray × Nat) :=
  (runInput n inputOps pos (input.size - pos) none).map fun (p, next, _) =>
    (input.extract p (p+n), next)

theorem take_eq (input : ByteArray) {pos : Nat} (n : Nat) (valid : pos ≤ input.size) :
    take input pos n = (slice input pos n).map (·, pos+n) := by
  by_cases fits : pos + n ≤ input.size
  · simp [take, slice, guard, fits, show ¬n > input.size - pos by omega]
  · simp [take, slice, guard, fits, show n > input.size - pos by omega]
    rfl

theorem take_size {input pos n bytes next} (valid : pos ≤ input.size)
    (ok : take input pos n = some (bytes,next)) :
    bytes.size = n ∧ next = pos+n ∧ next ≤ input.size := by
  rw [take, take_cursor] at ok
  split at ok
  · contradiction
  · cases ok
    rw [ByteArray.size_extract]
    omega

def le16 (a b : Nat) := le16Program.eval fun | 0 => a | _ => b

def le32 (a b c d : Nat) := le32Program.eval fun | 0 => a | 1 => b | 2 => c | _ => d

theorem le16_eq {a : Nat} (lo : a < 256) (b : Nat) : le16 a b = a + 256 * b := by
  change a ||| (b <<< 8) = _
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) lo, Nat.shiftLeft_eq]
  omega

theorem le16_lt {a b : Nat} (ha : a < 256) (hb : b < 256) : le16 a b < 2^16 := by
  rw [le16_eq ha]
  omega

theorem le32_eq {a b c : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (d : Nat) :
    le32 a b c d = a + 256*b + 65536*c + 16777216*d := by
  change le16 a b ||| (le16 c d <<< 16) = _
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (le16_lt ha hb), le16_eq ha,
    le16_eq hc, Nat.shiftLeft_eq]
  omega

theorem le32_lt {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    le32 a b c d < 2^32 := by
  rw [le32_eq ha hb hc]
  omega

/-- The two wide calls from the backward bit reader use this contract. -/
theorem le32_little (input : ByteArray) (i : Nat) :
    le32 (byteAt input i) (byteAt input (i+1)) (byteAt input (i+2)) (byteAt input (i+3)) =
      little input i 4 := by
  have ha : byteAt input i < 256 := UInt8.toNat_lt _
  have hb : byteAt input (i+1) < 256 := UInt8.toNat_lt _
  have hc : byteAt input (i+2) < 256 := UInt8.toNat_lt _
  rw [le32_eq ha hb hc]
  simp [little, Nat.add_assoc]
  omega

/-- For the three-byte block header C loads the high byte separately. -/
def header (input : ByteArray) (pos : Nat) :=
  le16 (byteAt input pos) (byteAt input (pos+1)) ||| (byteAt input (pos+2) <<< 16)

theorem header_eq (input : ByteArray) (pos : Nat) :
    header input pos = little input pos 3 := by
  have lo : byteAt input pos < 256 := UInt8.toNat_lt _
  have hi : byteAt input (pos+1) < 256 := UInt8.toNat_lt _
  have small : le16 (byteAt input pos) (byteAt input (pos+1)) < 2^16 := by rw [le16_eq lo]; omega
  rw [header, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt small, le16_eq lo, Nat.shiftLeft_eq]
  simp only [little, show pos+1+1 = pos+2 by rfl]
  omega

/-- On the caller's domain either checked path supplies the same value. -/
def floorLog2 (x : Nat) := (builtinLog2.eval x).getD 0

theorem floorLog2_eq {x : Nat} (pos : 0 < x) (bound : x < 2^32) :
    floorLog2 x = x.log2 := by
  rw [floorLog2, (highBit_eq pos bound).1]
  rfl

def start := startProgram.eval floorLog2

/-- A nonempty backed block makes the last-byte read and all bit
positions representable in the unsigned cursor. -/
theorem start_bounds {input : ByteArray} (ne : input.size ≠ 0) (limit : input.size ≤ 4000000) :
    input.size - startProgram.tailBytes < input.size ∧
    (input.size - startProgram.tailBytes) * startProgram.byteBits + 7 < 2^32 := by
  simp only [startProgram]
  omega

theorem start_eq : start = startBits := by
  funext input
  unfold start BitStart.eval startBits
  simp only [startProgram]
  cases e : input[input.size - 1]? with
  | none =>
    by_cases h : input.size = 0 <;> simp [guard, h] <;> rfl
  | some b =>
    have size : input.size ≠ 0 := by
      intro h
      rw [getElem?_neg input _ (by omega)] at e
      contradiction
    by_cases zero : b = 0
    · simp [guard, size, zero]; rfl
    · have ne := mt UInt8.toNat_inj.mp zero
      have bound := b.toNat_lt
      have pos : 0 < b.toNat := Nat.pos_of_ne_zero ne
      have log := floorLog2_eq pos (by omega)
      simp [guard, size, zero, log, Nat.mul_comm]

def smaller := smallerProgram.eval

theorem smaller_eq (a b : Nat) : smaller a b = min a b := by
  change (if a < b then a else b) = _
  split <;> omega

end RegScript.Zstd.Native
