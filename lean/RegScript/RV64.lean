import Std

/-! A small sequential RV64IM model. The PC is a word
offset from the linked entry. Memory operations issue requests in order.
The environment supplies the little-endian value of each load. The leaf
decoder permits writes only to caller-saved temporaries and argument
registers. Linked execution also models saved registers and calls. -/
namespace RegScript.RV64

inductive Trace where
  | fault
  | ret (value : Nat)
  | tail (target : Nat) (regs : Nat → Nat)
  | read (bytes addr : Nat) (resume : Nat → Trace)
  | write (bytes addr value : Nat) (next : Trace)

inductive Event where
  | read (bytes addr value : Nat)
  | write (bytes addr value : Nat)

/-- Consume the exact memory transcript up to a return or tail transfer.
An oversized load, fault or unfinished trace cannot satisfy the predicate. -/
def Trace.reaches : Trace → List Event → (Trace → Prop) → Prop
  | t@(.ret _), [], finish | t@(.tail _ _), [], finish => finish t
  | .read n a k, .read m b v :: rest, finish =>
    n = m ∧ a = b ∧ v < 2^(8*n) ∧ (k v).reaches rest finish
  | .write n a x k, .write m b v :: rest, finish =>
    n = m ∧ a = b ∧ x = v ∧ k.reaches rest finish
  | _, _, _ => False

def Trace.matches (t : Trace) (events : List Event) (result : Nat) : Prop :=
  t.reaches events fun
    | .ret v => v = result
    | _ => False

abbrev Registers := Nat → Nat

def add (x y : Nat) := (x + y) % 2^64
def sx (bits x : Nat) := if x < 2^(bits-1) then x else 2^64 - 2^bits + x
def subw (x y : Nat) := sx 32 ((x + 2^64 - y) % 2^32)
def srlw (x y : Nat) := sx 32 ((x % 2^32) >>> (y % 32))
def slli (x n : Nat) := (x <<< n) % 2^64

def srai (x n : Nat) := ((BitVec.ofNat 64 x).sshiftRight n).toNat

def sub (x y : Nat) := (x + 2^64 - y) % 2^64
def sltu (x y : Nat) := if x < y then 1 else 0
def addw (x y : Nat) := sx 32 ((x + y) % 2^32)
def sllw (x y : Nat) := sx 32 (slli x (y % 32) % 2^32)
def mul (x y : Nat) := (x * y) % 2^64
def mulhu (x y : Nat) := x * y / 2^64
def divu (x y : Nat) := if y = 0 then 2^64-1 else x / y

/-- DIVUW tests the low 32 bits of the divisor and sign-extends even
an unsigned quotient, including the all-ones result for zero. -/
def divuw (x y : Nat) :=
  sx 32 (if y % 2^32 = 0 then 2^32-1 else (x % 2^32) / (y % 2^32))

def auipc (pc imm : Nat) := add pc imm
def jalrTarget (base imm : Nat) := add base imm &&& (2^64-2)

private def bits (w lo width : Nat) := (w >>> lo) % 2^width

private def target (pc imm width : Nat) : Nat :=
  let addr := add (4 * pc) (sx width imm)
  if addr % 4 = 0 then addr / 4 else 2^64

inductive Op where
  | ret | tail | jump | beq | bne | blt | bge | bltu | bgeu
  | lb | lh | lw | ld | lbu | lhu | lwu | sb | sh | sw | sd
  | lui | srli | srai | xori | ori | sltiu | addiw | slliw
  | sub | sll | sltu | xor | srl | and | addw | sllw | mul | divu
  | addi | slli | andi | srliw | add | or | subw | srlw
  | slt | slti | mulhu | divuw
  | auipc | jal | jalr | illegal
  deriving DecidableEq

inductive Insn where
  | mk (op : Op) (dest left right : Nat)
  deriving DecidableEq

def volatile (i : Nat) :=
  (5 ≤ i && i ≤ 7) || (10 ≤ i && i ≤ 17) || (28 ≤ i && i ≤ 31)

/-- Branches and direct jumps carry absolute word indices. Ret is the
canonical JALR through ra. Indirect jumps read the old base register
even when that register is also the link destination. -/
private def decodeCore (linked : Bool) (pc w : Nat) : Insn :=
  let op := bits w 0 7
  let d := bits w 7 5
  let f := bits w 12 3
  let a := bits w 15 5
  let b := bits w 20 5
  let top := bits w 25 7
  let imm := sx 12 (bits w 20 12)
  let bad := Insn.mk .illegal 0 0 0
  if w = 0x00008067 then .mk .ret 0 0 0
  else if op = 0x67 && d = 0 && f = 0 && imm = 0 then .mk .tail 0 a 0
  else if linked && op = 0x67 && f = 0 then .mk .jalr d a imm
  else if op = 0x6f && (d = 0 || linked) then
    let offset := bits w 31 1 * 1048576 + bits w 12 8 * 4096 +
      bits w 20 1 * 2048 + bits w 21 10 * 2
    let dest := target pc offset 21
    if d = 0 then .mk .jump dest 0 0 else .mk .jal d 0 dest
  else if op = 0x63 then
    let offset := bits w 31 1 * 4096 + bits w 7 1 * 2048 + bits w 25 6 * 32 + bits w 8 4 * 2
    let kind := match f with
      | 0 => Op.beq | 1 => .bne | 4 => .blt | 5 => .bge | 6 => .bltu | 7 => .bgeu | _ => .illegal
    .mk kind (target pc offset 13) a b
  else if op = 0x23 then
    let off := sx 12 (top*32 + d)
    match f with
    | 0 => .mk .sb b a off
    | 1 => .mk .sh b a off
    | 2 => .mk .sw b a off
    | 3 => .mk .sd b a off
    | _ => bad
  else if (if linked then d == 0 else !volatile d) then bad
  else if linked && op = 0x17 then .mk .auipc d 0 (sx 32 (bits w 12 20 * 4096))
  else match op, f with
    | 0x37, _ => .mk .lui d 0 (sx 32 (bits w 12 20 * 4096))
    | 0x03, 1 => .mk .lh d a imm
    | 0x03, 2 => .mk .lw d a imm
    | 0x03, 5 => .mk .lhu d a imm
    | 0x03, 6 => .mk .lwu d a imm
    | 0x03, 0 => .mk .lb d a imm
    | 0x03, 3 => .mk .ld d a imm
    | 0x03, 4 => .mk .lbu d a imm
    | 0x13, 0 => .mk .addi d a imm
    | 0x13, 1 => if bits w 26 6 = 0 then .mk .slli d a (bits w 20 6) else bad
    | 0x13, 2 => .mk .slti d a imm
    | 0x13, 3 => .mk .sltiu d a imm
    | 0x13, 4 => .mk .xori d a imm
    | 0x13, 5 => match bits w 26 6 with
      | 0 => .mk .srli d a (bits w 20 6)
      | 16 => .mk .srai d a (bits w 20 6)
      | _ => bad
    | 0x13, 6 => .mk .ori d a imm
    | 0x13, 7 => .mk .andi d a imm
    | 0x1b, 0 => .mk .addiw d a imm
    | 0x1b, 1 => if top = 0 then .mk .slliw d a b else bad
    | 0x1b, 5 => if top = 0 then .mk .srliw d a b else bad
    | 0x33, 0 => match top with
      | 0 => .mk .add d a b | 1 => .mk .mul d a b | 32 => .mk .sub d a b | _ => bad
    | 0x33, 1 => if top = 0 then .mk .sll d a b else bad
    | 0x33, 2 => if top = 0 then .mk .slt d a b else bad
    | 0x33, 3 => match top with
      | 0 => .mk .sltu d a b | 1 => .mk .mulhu d a b | _ => bad
    | 0x33, 4 => if top = 0 then .mk .xor d a b else bad
    | 0x33, 5 => match top with
      | 0 => .mk .srl d a b | 1 => .mk .divu d a b | _ => bad
    | 0x33, 6 => if top = 0 then .mk .or d a b else bad
    | 0x33, 7 => if top = 0 then .mk .and d a b else bad
    | 0x3b, 0 => match top with
      | 0 => .mk .addw d a b | 32 => .mk .subw d a b | _ => bad
    | 0x3b, 1 => if top = 0 then .mk .sllw d a b else bad
    | 0x3b, 5 => match top with
      | 0 => .mk .srlw d a b | 1 => .mk .divuw d a b | _ => bad
    | _, _ => bad

def decode := decodeCore false
def decodeLinked := decodeCore true

private def loadUsing (decoder : Nat → Nat → Insn) : List Nat → Nat → List Insn
  | [], _ => []
  | a::b::c::d::rest, pc =>
    let ins := if a < 256 && b < 256 && c < 256 && d < 256 then
        decoder pc (a + b*256 + c*65536 + d*16777216)
      else .mk .illegal 0 0 0
    ins :: loadUsing decoder rest (pc+1)
  | _, _ => [.mk .illegal 0 0 0]

def load := loadUsing decode
def loadLinked := loadUsing decodeLinked

def get (r : Registers) (i : Nat) := if i = 0 then 0 else r i
def put (r : Registers) (i x : Nat) : Registers :=
  fun j => if j = i then x else r j

/-- Keep the arithmetic abstract during symbolic execution. This lets
the kernel reduce register dependencies without normalizing shifts and
masks on unknown input values. Only `rv` is used by `call`. -/
structure Alu where
  plus : Nat → Nat → Nat
  left : Nat → Nat → Nat
  mask : Nat → Nat → Nat
  subWord : Nat → Nat → Nat
  shift : Nat → Nat → Nat
  join : Nat → Nat → Nat
  signed : Nat → Nat → Nat
  low : Nat → Nat
  signedKey : Nat → Nat
  minus : Nat → Nat → Nat
  ltU : Nat → Nat → Nat
  xor : Nat → Nat → Nat
  right : Nat → Nat → Nat
  leftWord : Nat → Nat → Nat
  addWord : Nat → Nat → Nat
  mul : Nat → Nat → Nat
  mulHigh : Nat → Nat → Nat
  divide : Nat → Nat → Nat
  divideWord : Nat → Nat → Nat
  byte : Nat → Nat
  half : Nat → Nat

def rv : Alu where
  plus := add
  left := slli
  mask := (· &&& ·)
  subWord := subw
  shift := srlw
  join := (· ||| ·)
  signed := sx
  low := (· % 2^32)
  signedKey := (· ^^^ 2^63)
  minus := sub
  ltU := sltu
  xor := (· ^^^ ·)
  right := (· >>> ·)
  leftWord := sllw
  addWord := addw
  mul := mul
  mulHigh := mulhu
  divide := divu
  divideWord := divuw
  byte := (· % 256)
  half := (· % 65536)

def step (m : Alu) (ins : Insn) (pc : Nat) (r : Registers) (next : Nat → Registers → Trace) : Trace :=
  let .mk op d a b := ins
  let x := get r a
  let y := get r b
  let assign := fun v => next (pc+1) (put r d v)
  match op with
  | .ret => .ret (r 10)
  | .tail => .tail (m.mask x (2^64-2)) r
  | .jump => next d r
  | .beq => if x = y then next d r else next (pc+1) r
  | .bne => if x ≠ y then next d r else next (pc+1) r
  | .blt => if m.signedKey x < m.signedKey y then next d r else next (pc+1) r
  | .bge => if m.signedKey x ≥ m.signedKey y then next d r else next (pc+1) r
  | .bltu => if x < y then next d r else next (pc+1) r
  | .bgeu => if x ≥ y then next d r else next (pc+1) r
  | .sb => .write 1 (m.plus x b) (m.byte (get r d)) (next (pc+1) r)
  | .sh => .write 2 (m.plus x b) (m.half (get r d)) (next (pc+1) r)
  | .sw => .write 4 (m.plus x b) (m.low (get r d)) (next (pc+1) r)
  | .sd => .write 8 (m.plus x b) (get r d) (next (pc+1) r)
  | .lb => .read 1 (m.plus x b) (fun v => assign (m.signed 8 v))
  | .lh => .read 2 (m.plus x b) (fun v => assign (m.signed 16 v))
  | .lw => .read 4 (m.plus x b) (fun v => assign (m.signed 32 v))
  | .ld => .read 8 (m.plus x b) assign
  | .lbu => .read 1 (m.plus x b) assign
  | .lhu => .read 2 (m.plus x b) assign
  | .lwu => .read 4 (m.plus x b) assign
  | .lui => assign b
  | .srli => assign (m.right x b)
  | .srai => assign (srai x b)
  | .xori => assign (m.xor x b)
  | .ori => assign (m.join x b)
  | .slti => assign (m.ltU (m.signedKey x) (m.signedKey b))
  | .sltiu => assign (m.ltU x b)
  | .addiw => assign (m.addWord x b)
  | .slliw => assign (m.leftWord x b)
  | .sub => assign (m.minus x y)
  | .sll => assign (m.left x (y % 64))
  | .slt => assign (m.ltU (m.signedKey x) (m.signedKey y))
  | .sltu => assign (m.ltU x y)
  | .xor => assign (m.xor x y)
  | .srl => assign (m.right x (y % 64))
  | .and => assign (m.mask x y)
  | .addw => assign (m.addWord x y)
  | .sllw => assign (m.leftWord x y)
  | .mul => assign (m.mul x y)
  | .mulhu => assign (m.mulHigh x y)
  | .divu => assign (m.divide x y)
  | .divuw => assign (m.divideWord x y)
  | .addi => assign (m.plus x b)
  | .slli => assign (m.left x b)
  | .andi => assign (m.mask x b)
  | .srliw => assign (m.shift x b)
  | .add => assign (m.plus x y)
  | .or => assign (m.join x y)
  | .subw => assign (m.subWord x y)
  | .srlw => assign (m.shift x y)
  | .auipc | .jal | .jalr | .illegal => .fault

def run (m : Alu) (code : List Insn) : Nat → Nat → Registers → Trace
  | 0, _, _ => .fault
  | n+1, pc, r =>
    match code[pc]? with
    | none => .fault
    | some ins => step m ins pc r (run m code n)

/-- Unspecified entry registers remain arbitrary. Both arguments are
unsigned register contents under the caller's ABI preconditions. -/
def call (text : List Nat) (fuel a b : Nat) (r : Registers) :=
  run rv (load text 0) fuel 0 (put (put r 10 a) 11 b)

def call3 (text : List Nat) (fuel a b c : Nat) (r : Registers) :=
  run rv (load text 0) fuel 0 (put (put (put r 10 a) 11 b) 12 c)

def call4 (text : List Nat) (fuel a b c d : Nat) (r : Registers) :=
  run rv (load text 0) fuel 0 (put (put (put (put r 10 a) 11 b) 12 c) 13 d)

def call5 (text : List Nat) (fuel a b c d e : Nat) (r : Registers) :=
  run rv (load text 0) fuel 0 (put (put (put (put (put r 10 a) 11 b) 12 c) 13 d) 14 e)

end RegScript.RV64
