import RegScript.CSource.Dispatch.Policy
import RegScript.CSource.Policy.Code
import RegScript.CSourceCharge
import RegScript.CSourceValueOperations

/-! The switch projection checks the full statements and call order.
Read the charge arguments and short-circuit expressions inside those
statements from the same imported function. -/
namespace RegScript.CSource.PolicyInline
open VM
open RestrictedC.Verifier (Expr Stmt)

set_option maxRecDepth 8192

def imported := PolicyCode.selected "rs_policy_op" ⟨15,by decide⟩ rfl

private def startsCase : Stmt → Bool
  | .label .. | .fallback .. => true
  | _ => false

private def labeled (name : String) : Stmt → Option Stmt
  | .label (.enumVal label) rest =>
    if label = name then some rest else labeled name rest
  | _ => none

private def strip : Stmt → Stmt
  | .label _ rest => strip rest
  | s => s

private def findCase (name : String) : List Stmt → Option (List Stmt)
  | [] => none
  | s :: ss => match labeled name s with
    | some first => some (strip first :: ss.takeWhile (!startsCase ·))
    | none => findCase name ss

private def arm (name : String) : Option (List Stmt) := do
  let .block [_,_,_,.switch (.load (.param "kind" "unsigned int")) (.block cases)] :=
    imported.val.body | none
  findCase name cases

/-- The first argument is the left span length or the literal's
CompactSize. The pair operations also supply the right length. -/
inductive Count where
  | single | literal | longest | sum

private def len (name : String) : Expr → Bool
  | .load (.dot "len" "size_t" (.var v "RsSpan")) => name == v
  | _ => false

private def readCount : Expr → Option Count
  | .cast .integral "size_t" (.load (.var "n" "uint64_t"))
  | .cast .noop "size_t" (.load (.var "n" "uint64_t")) => some .literal
  | .cond "size_t" (.op ">" "int" a b) x y => do
    guard (len "a" a && len "b" b && len "a" x && len "b" y)
    return .longest
  | .op "+" "size_t" a b => do
    guard (len "a" a && len "b" b)
    return .sum
  | x => do guard (len "a" x); return .single

structure Fee where
  count : Count
  width : Nat

private def readFee : Expr → Option Fee
  | .call "_Bool" (.convert .function _ (.fn "debit" _)) [.load (.param "m" "Machine *"),
      .call "size_t" (.convert .function _ (.fn "units" _))
        [n,.convert .integral "size_t" (.num w "int")]] => do return ⟨← readCount n,w⟩
  | _ => none

private def writeArg : Stmt → Option Expr
  | .ret (.call "_Bool" (.convert .function _ (.fn "put_bool" _))
      [.load (.param "m" "Machine *"),.load (.param "dst" "unsigned int"),x]) => some x
  | _ => none

structure Comparison where
  charge : Fee
  value : Expr

private def readEqual : Option Comparison := do
  let [_,.branch (.unary "!" "int" pay) _ .absent,ret] ← arm "P_EQUAL" | none
  return ⟨← readFee pay,← writeArg ret⟩

private def readBinary : Option Comparison := do
  let [.branch (.op "||" "int" _ (.unary "!" "int" pay)) _ .absent,
      .eval (.op "=" "_Bool" (.var "value" "_Bool") v),ret] ← arm "P_BOOLAND" | none
  let .load (.var "value" "_Bool") ← writeArg ret | none
  return ⟨← readFee pay,v⟩

structure Unary where
  charge : Fee
  value : Expr
  verify : Expr
  output : Expr

private def readUnary : Option Unary := do
  let [.branch (.op "||" "int" _ (.unary "!" "int" pay)) _ .absent,
      .eval (.op "=" "_Bool" (.var "value" "_Bool") v),
      .branch test (.ret (.load (.var "value" "_Bool"))) .absent,ret] ← arm "P_TRUTH" | none
  return ⟨← readFee pay,v,test,← writeArg ret⟩

private def readMove : Option Fee := do
  let [.ret (.convert .truth "_Bool" (.op "&&" "int"
      (.op "&&" "int" _ (.convert .integral "int" pay)) _))] ← arm "P_MOVE" | none
  readFee pay

private def readLiteral : Option Fee := do
  let [.block [_,.ret (.convert .truth "_Bool" (.op "&&" "int" (.op "&&" "int"
      (.op "&&" "int" _ (.convert .integral "int" pay)) _) _))]] ← arm "P_CONST" | none
  readFee pay

/-- The implicit conversion disappears when size_t is uint64_t. -/
private def readSize : Option (Nat → UInt64) := do
  let [.ret (.convert .truth "_Bool" (.op "&&" "int" _
      (.convert .integral "int" (.call "_Bool" (.convert .function _ (.fn "write_word" _))
        [.load (.param "m" "Machine *"),.load (.param "dst" "unsigned int"),arg]))))] ←
    arm "P_SIZE" | none
  let x := match arg with
    | .convert .integral "uint64_t" v => v
    | v => v
  guard (len "a" x)
  return Nat.toUInt64

def size := readSize.get (by rfl)

theorem size_eq {n : Nat} (room : n ≤ 520) : (size n).toNat = n := by
  change n.toUInt64.toNat = n
  exact Nat.mod_eq_of_lt (by omega)

def equal := readEqual.get (by rfl)
def binary := readBinary.get (by rfl)
def unary := readUnary.get (by rfl)
def move := readMove.get (by rfl)
def literal := readLiteral.get (by rfl)

def Fee.ticks (f : Fee) (abi : Charge.SizeABI) (a : Nat) (b := 0) : Nat :=
  let n := match f.count with
    | .single => a
    | .literal => (BitVec.ofNat abi.bits a).toNat
    | .longest => if a > b then a else b
    | .sum => (BitVec.ofNat abi.bits a + BitVec.ofNat abi.bits b).toNat
  Charge.spanUnits abi n f.width

private theorem fits (abi : Charge.SizeABI) : 1040 < 2^abi.bits := by cases abi <;> decide

theorem equal_fee (abi : Charge.SizeABI) {a b : Nat} (ha : a ≤ 520) (hb : b ≤ 520) :
    equal.charge.ticks abi a b = units (max a b) := by
  change Charge.spanUnits abi (if a > b then a else b) 8 = _
  rw [show (if a > b then a else b) = max a b by split <;> omega]
  exact Charge.spanUnits_eq abi _ (by omega)

theorem binary_fee (abi : Charge.SizeABI) {a b : Nat} (ha : a ≤ 520) (hb : b ≤ 520) :
    binary.charge.ticks abi a b = units (a+b) := by
  have room := fits abi
  change Charge.spanUnits abi (BitVec.ofNat abi.bits a + BitVec.ofNat abi.bits b).toNat 8 = _
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2^abi.bits by omega),
    Nat.mod_eq_of_lt (show b < 2^abi.bits by omega),Nat.mod_eq_of_lt (by omega)]
  exact Charge.spanUnits_eq_bounded abi _ (by omega)

theorem unary_fee (abi : Charge.SizeABI) {a : Nat} (ha : a ≤ 520) :
    unary.charge.ticks abi a = units a :=
  Charge.spanUnits_eq abi _ ha

theorem move_fee (abi : Charge.SizeABI) {a : Nat} (ha : a ≤ 520) :
    move.ticks abi a = units a :=
  Charge.spanUnits_eq abi _ ha

theorem literal_fee (abi : Charge.SizeABI) {a : Nat} (ha : a ≤ 520) :
    literal.ticks abi a = units a := by
  have room := fits abi
  change Charge.spanUnits abi (BitVec.ofNat abi.bits a).toNat 8 = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact Charge.spanUnits_eq abi _ ha

private def data (name : String) : Expr → Bool
  | .convert .bit "const void *" (.load (.dot "data" "const uint8_t *" (.var v "RsSpan"))) =>
    name == v
  | _ => false

/-- The only observation of memcmp is whether its return is zero.
Reject even an empty comparison here to prove the C guard bypasses
the call when an input may have no backing pointer. -/
private def same (a b : Bytes) (n : Nat) : Option Bool := do
  guard (0 < n ∧ n ≤ a.length ∧ n ≤ b.length)
  return a.take n == b.take n

private def evaluate (op : UInt8) (a b : Bytes) (value : Option Bool) : Expr → Option Bool
  | .convert .truth "_Bool" x | .convert .integral "int" x => evaluate op a b value x
  | .load (.var "value" "_Bool") => value
  | .call "_Bool" (.convert .function _ (.fn "truth" _)) [.load (.var "a" "RsSpan")] =>
    some (TruthValue.truth a)
  | .call "_Bool" (.convert .function _ (.fn "truth" _)) [.load (.var "b" "RsSpan")] =>
    some (TruthValue.truth b)
  | .op "==" "int" (.load (.param "kind" "unsigned int"))
      (.convert .integral "unsigned int" (.enumVal label)) =>
    some (some op.toNat == ReleaseRoute.labelValue label)
  | .op "==" "int" x y => do
    guard (len "a" x && len "b" y)
    return a.length == b.length
  | .unary "!" "int" (.call "int" (.convert .function _ (.fn "memcmp" _)) [x,y,n]) => do
    guard (data "a" x && data "b" y && len "a" n)
    same a b a.length
  | .unary "!" "int" x => do
    if len "a" x then return a.length == 0
    return !(← evaluate op a b value x)
  | .op "&&" "int" x y => do
    if ← evaluate op a b value x then evaluate op a b value y else return false
  | .op "||" "int" x y => do
    if ← evaluate op a b value x then return true else evaluate op a b value y
  | .cond "int" c x y => do
    if ← evaluate op a b value c then evaluate op a b value x else evaluate op a b value y
  | _ => none

def compareBytes (a b : Bytes) := evaluate 0 a b none equal.value

theorem compare_eq (a b : Bytes) : compareBytes a b = some (a == b) := by
  change (if a.length == b.length then
    (if a.length == 0 then some true else same a b a.length) else some false) = _
  by_cases eq : a.length = b.length
  · by_cases empty : a.length = 0
    · have emp := List.length_eq_zero_iff.mp empty
      have emp' := List.length_eq_zero_iff.mp (eq.symm.trans empty)
      simp [emp,emp']
    · have pos : 0 < a.length := by omega
      have all : b.take a.length = b := by rw [eq,List.take_length]
      simp [empty,same,guard,all,← eq,pos]
  · have different : a ≠ b := fun h => eq (congrArg List.length h)
    simp [eq,different]

def combine (op : UInt8) (a b : Bytes) := evaluate op a b none binary.value

theorem combine_eq (op : UInt8) (a b : Bytes) :
    combine op a b = some (if ReleaseRoute.Test.conjunction.matchesKind op
      then TruthValue.truth a && TruthValue.truth b else TruthValue.truth a || TruthValue.truth b) := by
  change (if ReleaseRoute.Test.conjunction.matchesKind op then
    (if TruthValue.truth a then some (TruthValue.truth b) else some false)
    else if TruthValue.truth a then some true else some (TruthValue.truth b)) = _
  cases ReleaseRoute.Test.conjunction.matchesKind op <;> cases TruthValue.truth a <;> rfl

inductive Result where
  | verify (ok : Bool)
  | write (x : Bool)

def test (op : UInt8) (a : Bytes) : Option Result := do
  let v ← evaluate op a [] none unary.value
  if ← evaluate op a [] (some v) unary.verify then return .verify v
  return .write (← evaluate op a [] (some v) unary.output)

theorem test_eq (op : UInt8) (a : Bytes) :
    test op a = some (if ReleaseRoute.Test.verify.matchesKind op then .verify (TruthValue.truth a)
      else .write (if ReleaseRoute.Test.negate.matchesKind op
        then !(TruthValue.truth a) else TruthValue.truth a)) := by
  change (if ReleaseRoute.Test.verify.matchesKind op then some (.verify (TruthValue.truth a))
    else (if ReleaseRoute.Test.negate.matchesKind op
      then some (!(TruthValue.truth a)) else some (TruthValue.truth a)).bind (fun v => some (Result.write v))) = _
  split <;> first | rfl | split <;> rfl

end RegScript.CSource.PolicyInline
