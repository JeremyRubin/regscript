import RegScript.CSource.Clang.Verifier
import RegScript.Verifier.Source.Walk
import RegScript.CWalkResume

namespace RegScript.CSource.FrameBranch
open RestrictedC.Verifier (Expr Stmt Program WordABI)
open Native.Execute.FrameEnd (FrameWords)

/-- The walker checks both bounds before calling the operand service.
The successful return installs a saved frame and a new reader window. -/
structure Code where
  first : Expr
  split : Expr
  second : Expr
  resume : Expr
  initial : Expr
  condition : Stmt
  frame : Expr
  move : Stmt
  limit : Expr

namespace IR

private def rejecting : Stmt → Option Expr
  | .branch x (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent => some x
  | _ => none

private def source : Expr → Bool
  | .unary "!" "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, uint8_t, RsSpan *)"
        (.fn "rs_source" "_Bool (Machine *, uint8_t, RsSpan *)"))
      [.load (.param "m" "Machine *"), .load (.param "selector" "uint8_t"),
       .unary "&" "RsSpan *" (.var "condition" "RsSpan")]) => true
  | _ => false

/-- Split the recovered body at the call sites used by scan and
execution. In particular, neither bound may run after rs_source. -/
def read : Program → Option Code
  | ⟨"enter_branch","_Bool","static ",[⟨"m","Machine *",none,none,false⟩,
      ⟨"r","Reader *",none,none,false⟩,⟨"f","Frame *",none,none,false⟩,
      ⟨"selector","uint8_t",none,none,false⟩,⟨"yes_size","uint64_t",none,none,false⟩,
      ⟨"no_size","uint64_t",none,none,false⟩,⟨"scan","_Bool",none,none,false⟩],
    .block [first,.declare [⟨"split","uint32_t",some mid,none,false⟩],
      second,.declare [⟨"resume","uint32_t",some stop,none,false⟩],
      .declare [⟨"enter_true","_Bool",some initial,none,false⟩],
      .branch (.unary "!" "int" (.load (.param "scan" "_Bool")))
        (.block [.declare [⟨"condition","RsSpan",none,none,false⟩],call,cond]) .absent,
      .eval (.op "=" "Frame" (.unary "*" "Frame" (.load (.param "f" "Frame *"))) saved),
      move,.eval (.op "=" "size_t"
        (.dot "len" "size_t" (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *")))) limit),
      .ret (.convert .truth "_Bool" (.num 1 "int"))]⟩ => do
    guard (source (← rejecting call))
    return ⟨← rejecting first,mid,← rejecting second,stop,initial,cond,saved,move,limit⟩
  | _ => none

private def pos : Expr → Bool
  | .load (.arrow "pos" "size_t" (.load (.param "r" "Reader *"))) => true
  | _ => false

private def split : Expr → Bool
  | .convert .integral "size_t" (.load (.var "split" "uint32_t")) => true
  | _ => false

private def remaining (cursor : Expr → Bool) : Expr → Bool
  | .op "-" "size_t"
      (.load (.dot "len" "size_t" (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *"))))) x =>
    cursor x
  | _ => false

/-- A successful guard is the complement of the C rejection test.
The caller supplies the unsigned length and remaining room in bytes. -/
private def guardSize (name : String) (cursor : Expr → Bool) (n room : UInt64) : Expr → Option Unit
  | .op op "int" (.load (.param param "uint64_t")) rhs => do
    guard (param == name)
    match rhs with
    | .convert .integral "uint64_t" x => guard (remaining cursor x)
    | x => guard (remaining cursor x)
    match op with
    | ">" => guard (n ≤ room)
    | ">=" => guard (n < room)
    | _ => none
  | _ => none

def first (code : Code) (n len pc : UInt64) := guardSize "yes_size" pos n (len - pc) code.first
def second (code : Code) (n len : UInt64) (mid : UInt32) :=
  guardSize "no_size" split n (len - mid.toUInt64) code.second

/-- The unsigned-long ABI drops the identity promotion on the left
of the first addition. The second addition always widens split. -/
def midpoint (code : Code) (start yesSize : UInt64) : Option UInt32 := do
  match code.split with
  | .cast .integral "uint32_t" (.op "+" "uint64_t" (.convert .integral "uint64_t" x)
      (.load (.param "yes_size" "uint64_t")))
  | .cast .integral "uint32_t" (.op "+" "unsigned long" x (.load (.param "yes_size" "uint64_t"))) =>
    guard (pos x)
    return (start + yesSize).toUInt32
  | _ => none

/-- Compare each unsigned arm length before adding it to the cursor. -/
def bounds (code : Code) (pc len yesSize noSize : UInt64) : Option Unit := do
  first code yesSize len pc
  let mid ← midpoint code pc yesSize
  second code noSize len mid

private def endPoint (code : Code) (mid : UInt32) (noSize : UInt64) : Option UInt32 :=
  match code.resume with
  | .cast .integral "uint32_t" (.op "+" "uint64_t" (.convert .integral "uint64_t"
      (.load (.var "split" "uint32_t"))) (.load (.param "no_size" "uint64_t"))) =>
    some (mid.toUInt64 + noSize).toUInt32
  | _ => none

private def bool : Expr → Option Bool
  | .convert .truth "_Bool" (.num n "int") => some (n != 0)
  | _ => none

private def bad (xs : List UInt8) : Expr → Option Bool
  | .op "||" "int" a b => do
    if ← bad xs a then return true
    bad xs b
  | .op "!=" "int" (.load (.dot "len" "size_t" (.var "condition" "RsSpan")))
      (.convert .integral "size_t" (.num n "int")) => some (xs.length != n)
  | .op "!=" "int" (.convert .integral "int" (.convert .unqual "uint8_t"
      (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" (.var "condition" "RsSpan")))
        (.num idx "int")))) (.num n "int") => return (← xs[idx]?).toNat != n
  | _ => none

def condition (code : Code) (xs : List UInt8) : Option Bool := do
  let .branch (.load (.arrow "deques" "Deques *" (.load (.param "m" "Machine *"))))
      _ legacy := code.condition | none
  let init ← bool code.initial
  let .branch (.unary "!" "int" (.load (.dot "len" "size_t" (.var "condition" "RsSpan"))))
    (.eval (.op "=" "_Bool" (.var "enter_true" "_Bool") empty)) check := legacy | none
  if xs.isEmpty then bool empty
  else
    guard (!(← bad xs (← rejecting check)))
    return init

private def outside (i : Nat) : Expr → Option Bool
  | .op "||" "int"
      (.op "<" "int" (.convert .integral "int" (.load (.param "selector" "uint8_t"))) (.num lo "int"))
      (.op ">=" "int" (.convert .integral "int" (.load (.param "selector" "uint8_t"))) (.num hi "int")) =>
    some (decide (i < lo) || decide (i ≥ hi))
  | _ => none

private def byteLoop (xs : List UInt8) : Stmt → Option Bool
  | .block [.forLoop
      (.declare [⟨"i","size_t",some (.convert .integral "size_t" (.num 0 "int")),none,false⟩])
      (.op "<" "int" (.load (.var "i" "size_t"))
        (.load (.dot "len" "size_t" (.var "condition" "RsSpan"))))
      (.unary "++" "size_t" (.var "i" "size_t"))
      (.eval (.update "|=" "_Bool" "int" (.var "enter_true" "_Bool")
        (.op "!=" "int" (.convert .integral "int" (.convert .unqual "uint8_t"
          (.index "const uint8_t" (.load (.dot "data" "const uint8_t *" (.var "condition" "RsSpan")))
            (.load (.var "i" "size_t"))))) (.num 0 "int"))))] =>
    some (xs.any (· != 0))
  | _ => none

def packedCondition (code : Code) (selector : UInt8) (xs : List UInt8) : Option Bool := do
  let .branch (.load (.arrow "deques" "Deques *" (.load (.param "m" "Machine *"))))
      (.block [check,.eval (.op "=" "_Bool" (.var "enter_true" "_Bool") init),
        .branch test loop .absent]) _ := code.condition | none
  let .op "&&" "int" strict size ← rejecting check | none
  let needsWord ← outside selector.toNat strict
  let invalid ← bad xs size
  if needsWord && invalid then none
  let initial ← bool init
  if ← outside selector.toNat test then return initial || (← byteLoop xs loop)
  return initial

def scan (code : Code) := bool code.initial

private def saved (parent : UInt64) (stop : UInt32) : Expr → Option FrameWords
  | .load (.literal "Frame" (.init "Frame" [
      .cast .integral "uint32_t" (.load (.dot "len" "size_t"
        (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *"))))),
      .load (.var "resume" "uint32_t"),.zero "uint8_t",.zero "uint8_t",.zero "uint16_t"])) =>
    some ⟨parent.toUInt32,stop,0,0,0⟩
  | _ => none

private def move (takeYes : Bool) (start : UInt64) (mid : UInt32) : Stmt → Option UInt64
  | .branch (.unary "!" "int" (.load (.var "enter_true" "_Bool")))
      (.eval (.op "=" "size_t" (.arrow "pos" "size_t" (.load (.param "r" "Reader *"))) x))
      .absent => do
    if takeYes then return start
    guard (split x)
    return mid.toUInt64
  | _ => none

private def limit (takeYes : Bool) (mid stop : UInt32) : Expr → Option UInt32
  | .cond "uint32_t" (.convert .integral "int" (.load (.var "enter_true" "_Bool"))) x y =>
    if takeYes then limit takeYes mid stop x else limit takeYes mid stop y
  | .load (.var "split" "uint32_t") => some mid
  | .load (.var "resume" "uint32_t") => some stop
  | _ => none

def install (code : Code) (parent start yesSize noSize : UInt64) (takeYes : Bool) :
    Option (FrameWords × UInt64 × UInt64) := do
  let mid ← midpoint code start yesSize
  let stop ← endPoint code mid noSize
  let frame ← saved parent stop code.frame
  let pc ← move takeYes start mid code.move
  let .convert .integral "size_t" l := code.limit | none
  return (frame,pc,(← limit takeYes mid stop l).toUInt64)

end IR
end RegScript.CSource.FrameBranch
