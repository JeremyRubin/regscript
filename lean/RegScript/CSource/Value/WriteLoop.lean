import RegScript.Verifier.IR
import RegScript.CSource.Value.Serialize

/-! The two serialization loops write one byte per iteration and
shift only after the store. Model the complete destination so a
write outside the specified prefix is observable. -/
namespace RegScript.CSource.WordStore
open RestrictedC.Verifier

/-- Execute a descending loop on an existing byte array. The caller
supplies a positive counter to the body, so predecrement and indexing
at counter minus one both select the same slot without underflow. -/
def fill (shift : Nat) : Nat → UInt64 → Bytes → Option (UInt64 × Bytes)
  | 0, v, buf => some (v,buf)
  | n+1, v, buf => do
    guard (n < buf.length)
    let written := buf.set n v.toUInt8
    guard (shift < 64)
    fill shift n (v >>> shift.toUInt64) written

/-- For a little-endian result the slot is width minus the descending
counter. The list argument is the suffix starting at that slot. -/
def fillLeft (shift : Nat) : Nat → UInt64 → Bytes → Option (UInt64 × Bytes)
  | 0, v, buf => some (v,buf)
  | _+1, _, [] => none
  | n+1, v, _::tail => do
    guard (shift < 64)
    let (rest,bytes) ← fillLeft shift n (v >>> shift.toUInt64) tail
    return (rest,v.toUInt8 :: bytes)

private def element : Expr → Bool
  | .index "uint8_t" (.load (.param "bytes" "uint8_t *"))
      (.unary "--" "size_t" (.param "width" "size_t")) => true
  | _ => false

private def localSlot : Expr → Bool
  | .index "uint8_t" (.convert .array "uint8_t *" (.var "out" "uint8_t[8]"))
      (.cond "unsigned int" (.convert .integral "int" (.load (.param "little" "_Bool")))
        (.op "-" "unsigned int" (.load (.param "width" "unsigned int")) (.load (.var "i" "unsigned int")))
        (.op "-" "unsigned int" (.load (.var "i" "unsigned int"))
          (.convert .integral "unsigned int" (.num 1 "int")))) => true
  | _ => false

private def body (slot : Expr → Bool) : Stmt → Option Nat
  | .block [
      .eval (.op "=" "uint8_t" target
        (.cast .integral "uint8_t" (.load (.param "value" "uint64_t")))),
      .eval (.update ">>=" "uint64_t" "uint64_t" (.param "value" "uint64_t") (.num n "int"))] => do
    guard (slot target)
    return n
  | _ => none

def address (width : Nat) (v : UInt64) (buf : Bytes) (p : Program) : Option Bytes := do
  let [⟨"bytes","uint8_t *",none,none,false⟩,⟨"width","size_t",none,none,false⟩,
       ⟨"value","uint64_t",none,none,false⟩] := p.params | none
  let .block [.whileLoop (.load (.param "width" "size_t")) step] := p.body | none
  return (← fill (← body element step) width v buf).2

private def localLoop : Stmt → Option Nat
  | .forLoop (.declare [⟨"i","unsigned int",some (.load (.param "width" "unsigned int")),none,false⟩])
      (.op ">" "int" (.load (.var "i" "unsigned int")) (.convert .integral "unsigned int" (.num 0 "int")))
      (.unary "--" "unsigned int" (.var "i" "unsigned int")) step => body localSlot step
  | _ => none

private def reject (width : Nat) : Stmt → Option Bool
  | .branch (.op "||" "int" (.unary "!" "int" (.load (.param "width" "unsigned int")))
      (.op ">" "int" (.convert .integral "unsigned long" (.load (.param "width" "unsigned int")))
        (.sizeOfExpr (.group (.var "out" "uint8_t[8]")))))
      (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent =>
    some (width == 0 || width > 8)
  | _ => none

private def send (width : Nat) (buf : Bytes) : Expr → Option Bytes
  | .convert .integral "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
        (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)"))
      [.load (.param "m" "Machine *"),.load (.param "dst" "unsigned int"),
       .load (.literal "RsSpan" (.init "RsSpan" [
         .convert .noop "const uint8_t *" (.convert .array "uint8_t *" (.var "out" "uint8_t[8]")),
         .convert .integral "size_t" (.load (.param "width" "unsigned int"))]))]) => do
    guard (width ≤ buf.length)
    return buf.take width
  | _ => none

private def finish (width : Nat) (v : UInt64) (buf : Bytes) : Stmt → Option (Option Bytes)
  | .ret (.convert .truth "_Bool" (.op "&&" "int"
      (.op "==" "int" (.load (.param "value" "uint64_t")) (.convert .integral "uint64_t" (.num n "int")))
      call)) => do
    if v != n.toUInt64 then return none
    return some (← send width buf call)
  | _ => none

/-- The inner option distinguishes a false return from a request to
write a span. The outer option tracks stuck execution. Model the
initial contents of the local eight-byte array as arbitrary. -/
def checked (little : Bool) (v : UInt64) (width : UInt8) (buf : Bytes) (p : Program) : Option (Option Bytes) := do
  let [⟨"m","Machine *",none,none,false⟩,⟨"dst","unsigned int",none,none,false⟩,
       ⟨"value","uint64_t",none,none,false⟩,⟨"width","unsigned int",none,none,false⟩,
       ⟨"little","_Bool",none,none,false⟩] := p.params | none
  let .block [.declare [⟨"out","uint8_t[8]",none,none,false⟩],test,step,result] := p.body | none
  if ← reject width.toNat test then return none
  let (rest,written) ← (if little then fillLeft else fill) (← localLoop step) width.toNat v buf
  finish width.toNat rest written result

open BaseValue

theorem fill_eq (width : Nat) (v : UInt64) (buf : Bytes) (enough : width ≤ buf.length) :
    fill 8 width v buf = some ((uintLoop 8 width v).1,(uintLoop 8 width v).2 ++ buf.drop width) := by
  induction width generalizing v buf with
  | zero => simp [fill,uintLoop]
  | succ n ih =>
    have inside : n < buf.length := enough
    have room : n < (buf.set n v.toUInt8).length := by simpa using inside
    rw [fill]
    simp only [guard,inside,↓reduceIte,show 8 < 64 from by decide,pure,bind,Option.bind_some]
    rw [ih _ _ (by omega),List.drop_eq_getElem_cons room,List.getElem_set_self,
      List.drop_set_of_lt (by omega),uintLoop]
    simp

theorem fillLeft_eq (width : Nat) (v : UInt64) (buf : Bytes) (enough : width ≤ buf.length) :
    fillLeft 8 width v buf =
      some ((uintLoop 8 width v).1,(uintLoop 8 width v).2.reverse ++ buf.drop width) := by
  induction width generalizing v buf with
  | zero => simp [fillLeft,uintLoop]
  | succ n ih =>
    cases buf with
    | nil => simp at enough
    | cons x xs =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at enough
      simp [fillLeft,guard,ih _ _ enough,uintLoop]

end RegScript.CSource.WordStore
