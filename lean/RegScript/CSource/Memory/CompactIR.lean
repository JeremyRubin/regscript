import RegScript.CSource.Memory.Compact
import RegScript.CSource.Memory.Imports

namespace RegScript.CSource.CompactIR
open RestrictedC (CompactLimit CompactProgram CompactABI compactProgram)
open RestrictedC.Verifier (Expr Stmt Program)

private def limit (ty : String) : Expr → Option CompactLimit
  | .convert .integral t (.num n "unsigned int") => do
    guard (t == ty)
    return .literal32 n
  | .num n t => do
    guard (t == ty)
    return .literal64 n
  | .op "<<" t (.num 1 u) (.num bits "int") => do
    guard (t == ty && u == ty && bits < 64)
    return .power bits
  | .cond t (.op "==" "int" (.load (.var "width" "unsigned int"))
      (.convert .integral "unsigned int" (.num n "int"))) yesArm noArm => do
    guard (t == ty)
    return .forWidth n (← limit ty yesArm) (← limit ty noArm)
  | _ => none

private def widthArg : Expr → Bool
  | .convert .integral "size_t" (.load (.var "width" "unsigned int"))
  | .load (.var "width" "unsigned int") => true
  | _ => false

/-- Bind the unsigned induction variable to both the payload index
and the shift count. The byte is widened before shifting. -/
private def stride : Stmt → Option Nat
  | .forLoop (.declare [⟨"i","unsigned int",
      some (.convert .integral "unsigned int" (.num 0 "int")),none,false⟩])
      (.op "<" "int" (.load (.var "i" "unsigned int")) (.load (.var "width" "unsigned int")))
      (.unary "++" "unsigned int" (.var "i" "unsigned int"))
      (.eval (.update "|=" "uint64_t" "uint64_t" (.var "value" "uint64_t")
        (.op "<<" "uint64_t"
          (.cast .integral "uint64_t" (.convert .unqual "uint8_t" (.index "const uint8_t"
            (.load (.dot "data" "const uint8_t *" (.var "payload" "RsSpan")))
            (.load (.var "i" "unsigned int")))))
          (.op "*" "unsigned int" (.convert .integral "unsigned int" (.num n "int"))
            (.load (.var "i" "unsigned int")))))) => some n
  | _ => none

/-- Both failed calls return before any output assignment. The long
form assigns through out before testing the minimum encoding. -/
def decode : Program → Option CompactProgram
  | ⟨"rs_compact","_Bool","",[⟨"r","Reader *",none,none,false⟩,⟨"out","uint64_t *",none,none,false⟩],
     .block [
       .declare [⟨"marker","uint8_t",none,none,false⟩],
       .branch (.unary "!" "int" (.call "_Bool"
         (.convert .function "_Bool (*)(Reader *, uint8_t *)"
           (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
         [.load (.param "r" "Reader *"),.unary "&" "uint8_t *" (.var "marker" "uint8_t")]))
         (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
       .branch (.op "<" "int" (.convert .integral "int" (.load (.var "marker" "uint8_t")))
           (.num marker "int"))
         (.block [.eval (.op "=" "uint64_t" (.unary "*" "uint64_t" (.load (.param "out" "uint64_t *")))
           (.convert .integral "uint64_t" (.load (.var "marker" "uint8_t")))),
           .ret (.convert .truth "_Bool" (.num 1 "int"))]) .absent,
       .declare [⟨"width","unsigned int",some (.op "<<" "unsigned int" (.num base "unsigned int")
         (.op "-" "int" (.convert .integral "int" (.load (.var "marker" "uint8_t")))
           (.num origin "int"))),none,false⟩],
       .declare [⟨"payload","RsSpan",none,none,false⟩],
       .branch (.unary "!" "int" (.call "_Bool"
         (.convert .function "_Bool (*)(Reader *, size_t, RsSpan *)"
           (.fn "rs_take" "_Bool (Reader *, size_t, RsSpan *)"))
         [.load (.param "r" "Reader *"),width,.unary "&" "RsSpan *" (.var "payload" "RsSpan")]))
         (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
       .declare [⟨"value","uint64_t",some (.convert .integral "uint64_t" (.num init "int")),none,false⟩],
       loop,
       .eval (.op "=" "uint64_t" (.unary "*" "uint64_t" (.load (.param "out" "uint64_t *")))
         (.load (.var "value" "uint64_t"))),
       .ret (.convert .truth "_Bool" (.op ">=" "int" (.load (.var "value" "uint64_t")) minimum))]⟩ => do
    guard (marker == origin && widthArg width)
    let threshold ← limit "unsigned long" minimum <|> limit "unsigned long long" minimum
    return ⟨marker,base,init,← stride loop,threshold⟩
  | _ => none

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem generated (abi : CompactABI) :
    (Clang.read (compactProgram.tree abi)).bind decode = some compactProgram := by
  cases abi <;> rfl

/-- The specialized parser accepts exactly the Clang declarations
of the three generated layouts. All three parses succeed, so equal
failures cannot witness the right-hand side. -/
theorem read_iff (t : Tree) : CompactRead.read t = some compactProgram ↔
    ∃ abi, Clang.read t = Clang.read (compactProgram.tree abi) := by
  constructor
  · intro read
    obtain ⟨abi,tree⟩ := CompactRead.sound read
    exact ⟨abi,congrArg Clang.read tree⟩
  · rintro ⟨abi,same⟩
    obtain ⟨_,parsed,_⟩ := Option.bind_eq_some_iff.mp (generated abi)
    rw [parsed] at same
    rw [Clang.sound same,← Clang.sound parsed,CompactRead.round_trip]

def code := Clang.Helpers.memory[3].program

theorem decoded {t : Tree} (source : Clang.read t = some code)
    (reader : CompactRead.read t = some compactProgram) : decode code = some compactProgram := by
  obtain ⟨abi,same⟩ := (read_iff _).mp reader
  have h := generated abi
  rw [← same,source,Option.bind_some] at h
  exact h

end RegScript.CSource.CompactIR
