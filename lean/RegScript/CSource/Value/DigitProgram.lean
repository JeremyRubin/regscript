import RegScript.CSource.Dispatch.Table
import RegScript.CSource.Value.Parser
import RegScript.CSource.Value.Digits
import RegScript.CSourceCharge
import RegScript.ReleaseDigitFields

namespace RegScript.CSource.DigitProgram
open RestrictedC.Verifier Clang

set_option maxRecDepth 16384

/-- Select the same typed body through the C parser and through dispatch. -/
def imported : {p : Program // Clang.read Value.importedDigits = some p ∧
    Dispatch.lookup "digits" = some p} := by
  let body := Release.value[1]
  have mem : body ∈ Release.value := List.getElem_mem (by decide)
  have all : body ∈ Release.imports :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))
  exact ⟨body.program, Release.value_read _ mem, Dispatch.lookup_import all⟩

structure Args where
  offset : UInt8
  width : UInt8
  count : UInt8

def Args.byte (a : Args) : String → Option UInt8
  | "offset" => some a.offset
  | "width" => some a.width
  | "count" => some a.count
  | _ => none

def Args.fits (a : Args) (len : Nat) :=
  ValueDigits.fits a.offset.toNat a.width.toNat a.count.toNat len

private def reads (name : String) : Expr → Bool
  | .unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Reader *, uint8_t *)"
      (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
      [.load (.param "r" "Reader *"),.unary "&" "uint8_t *" (.var x "uint8_t")]) => x == name
  | _ => false

/-- The packed fields encode width and count minus one. Match the
promotions and assignments before interpreting them as unsigned bytes. -/
private def packed : Stmt → Bool
  | .block [
      .declare [⟨"hi","uint8_t",none,none,false⟩,⟨"lo","uint8_t",none,none,false⟩],
      .branch (.op "||" "int" hi lo) (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
      .branch (.op "&&" "int"
        (.op ">=" "int" (.convert .integral "int" (.load (.var "hi" "uint8_t"))) (.num 98 "int"))
        (.op "<=" "int" (.convert .integral "int" (.load (.var "hi" "uint8_t"))) (.num 127 "int")))
        (.block [.eval (.update "-=" "uint8_t" "int" (.var "hi" "uint8_t") (.num 98 "int")),
          .eval (.op "=" "uint8_t" (.var "offset" "uint8_t") (.convert .integral "uint8_t" (.num 0 "int")))])
        (.branch (.op "||" "int" off (.op "&&" "int"
           (.op "<" "int" (.convert .integral "int" (.load (.var "hi" "uint8_t"))) (.num 30 "int"))
           (.unary "!" "int" (.load (.var "offset" "uint8_t")))))
          (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent),
      .branch (.unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Machine *, uint8_t, RsSpan *)"
          (.fn "rs_source" "_Bool (Machine *, uint8_t, RsSpan *)"))
          [.load (.param "m" "Machine *"),.convert .integral "uint8_t" (.op ">>" "int"
            (.convert .integral "int" (.load (.var "hi" "uint8_t"))) (.num 1 "int")),
            .unary "&" "RsSpan *" (.var "value" "RsSpan")]))
        (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
      .eval (.op "=" "uint8_t" (.var "count" "uint8_t") (.convert .integral "uint8_t"
        (.op "+" "int" (.op "|" "int" (.op "<<" "int" (.op "&" "int"
          (.convert .integral "int" (.load (.var "hi" "uint8_t"))) (.num 1 "int")) (.num 5 "int"))
          (.op ">>" "int" (.convert .integral "int" (.load (.var "lo" "uint8_t"))) (.num 3 "int")))
          (.num 1 "int")))),
      .eval (.op "=" "uint8_t" (.var "width" "uint8_t") (.convert .integral "uint8_t"
        (.op "+" "int" (.op "&" "int" (.convert .integral "int" (.load (.var "lo" "uint8_t")))
          (.num 7 "int")) (.num 1 "int"))))] =>
    reads "hi" hi && reads "lo" lo && reads "offset" off
  | _ => false

def unpack (hi lo offset : UInt8) : UInt8 × Args :=
  (hi >>> 1,⟨offset,(lo &&& 7) + 1,(((hi &&& 1) <<< 5) ||| (lo >>> 3)) + 1⟩)

theorem unpack_eq (hi lo offset : UInt8) :
    let f := ReleaseDigitFields.decode hi lo
    unpack hi lo offset = (f.source,⟨offset,f.width,f.count.toUInt8⟩) := by
  rw [ReleaseDigitFields.bytewise]
  simp only [unpack]
  congr 2 <;> apply UInt8.toNat_inj.mp <;>
    simp only [Nat.toUInt8, UInt8.toNat_ofNat', UInt8.toNat_add, UInt8.toNat_shiftLeft,
      UInt8.toNat_shiftRight, UInt8.toNat_and, UInt8.toNat_or, UInt8.reduceToNat]
  · rw [Nat.shiftRight_eq_div_pow]
    have := hi.toNat_lt
    exact (Nat.mod_eq_of_lt (show hi.toNat / 2 < 2^8 by omega)).symm
  · rw [show lo.toNat &&& 7 = lo.toNat % 8 from Nat.and_two_pow_sub_one_eq_mod _ 3]
  · have := lo.toNat_lt
    have low : lo.toNat / 8 < 2^5 := by omega
    have high : (hi.toNat % 2) <<< 5 < 2^8 := by rw [Nat.shiftLeft_eq]; omega
    rw [show hi.toNat &&& 1 = hi.toNat % 2 from Nat.and_two_pow_sub_one_eq_mod _ 1,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt high, ← Nat.shiftLeft_add_eq_or_of_lt low,
      Nat.shiftLeft_eq]

theorem unpack_bounds (hi lo offset : UInt8) :
    let (src,a) := unpack hi lo offset
    src < 128 ∧ 1 ≤ a.width ∧ a.width ≤ 8 ∧ 1 ≤ a.count ∧ a.count ≤ 64 := by
  rw [unpack_eq]
  have bounds := ReleaseDigitFields.bounds hi lo
  simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt8.reduceToNat,
    Nat.toUInt8, UInt8.toNat_ofNat']
  omega

structure Body where
  capacity : Expr
  price : Expr
  fill : Stmt
  length : Expr

private def parse (p : Program) : Option Body := do
  let [⟨"m","Machine *",none,none,false⟩,⟨"r","Reader *",none,none,false⟩,
       ⟨"dst","unsigned int",none,none,false⟩] := p.params | none
  let .block [.declare [⟨"value","RsSpan",none,none,false⟩],
      .declare [⟨"offset","uint8_t",none,none,false⟩,⟨"width","uint8_t",none,none,false⟩,
        ⟨"count","uint8_t",none,none,false⟩,⟨"result","uint8_t[64]",none,none,false⟩],
      hiLo,readFields,normalize,select,setCount,setWidth,
      .branch (.op "||" "int" capacity (.unary "!" "int" (.call "_Bool"
        (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
        [.load (.param "m" "Machine *"),price])))
        (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
      fill,.ret (.call "_Bool" (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
        (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)"))
        [.load (.param "m" "Machine *"),.load (.param "dst" "unsigned int"),
         .load (.literal "RsSpan" (.init "RsSpan" [
           .convert .noop "const uint8_t *" (.convert .array "uint8_t *" (.var "result" "uint8_t[64]")),
           length]))])] := p.body | none
  guard (packed (.block [hiLo,readFields,normalize,select,setCount,setWidth]))
  return ⟨capacity,price,fill,length⟩

def body := (parse imported.val).get (by rfl)

/-- The only promoted signed operands are bytes and nonnegative
integer literals. The capacity test itself uses size_t arithmetic. -/
def number (abi : Charge.SizeABI) (a : Args) (len : Nat) : Expr → Option Nat
  | .load (.var x "uint8_t") => do return (← a.byte x).toNat
  | .load (.dot "len" "size_t" (.var "value" "RsSpan")) => some (len % 2^abi.bits)
  | .num n "int" => do guard (n < 2^31); return n
  | .convert .integral "int" e => number abi a len e
  | .cast .integral "size_t" e | .convert .integral "size_t" e => do
    return (← number abi a len e) % 2^abi.bits
  | .op "+" "size_t" l r => do
    return ((← number abi a len l) + (← number abi a len r)) % 2^abi.bits
  | .op "*" "size_t" l r => do
    return ((← number abi a len l) * (← number abi a len r)) % 2^abi.bits
  | _ => none

private def rejects (abi : Charge.SizeABI) (a : Args) (len : Nat) : Expr → Option Bool
  | .op "<" "int" l r => do return (← number abi a len l) < (← number abi a len r)
  | .op ">" "int" l r => do return (← number abi a len l) > (← number abi a len r)
  | _ => none

private def check (abi : Charge.SizeABI) (a : Args) (len : Nat) : List Expr → Option (Option Nat)
  | [] => do return some (← number abi a len body.price)
  | test :: rest => do
    if ← rejects abi a len test then return none
    check abi a len rest

theorem size_byte (abi : Charge.SizeABI) (b : UInt8) : b.toNat % 2^abi.bits = b.toNat := by
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_lt_of_le b.toNat_lt (by cases abi <;> decide)

def packedCharge (abi : Charge.SizeABI) (hi lo offset : UInt8) (len : Nat) :=
  check abi (unpack hi lo offset).2 len [body.capacity]

theorem packedCharge_eq (abi : Charge.SizeABI) (hi lo offset : UInt8)
    {len : Nat} (small : len ≤ 520) :
    let a := (unpack hi lo offset).2
    packedCharge abi hi lo offset len = some (if a.fits len then some a.count.toNat else none) := by
  intro a
  have bounds : 1 ≤ a.width ∧ a.width ≤ 8 ∧ 1 ≤ a.count ∧ a.count ≤ 64 :=
    (unpack_bounds hi lo offset).2
  simp only [UInt8.le_iff_toNat_le] at bounds
  change 1 ≤ a.width.toNat ∧ a.width.toNat ≤ 8 ∧ 1 ≤ a.count.toNat ∧ a.count.toNat ≤ 64 at bounds
  let m := 2^abi.bits
  change (if decide ((a.offset.toNat % m + (a.width.toNat % m * (a.count.toNat % m)) % m) % m >
        ((8 % m) * (len % m)) % m) then some none
    else some (some (a.count.toNat % m))) = _
  have word : 2^32 ≤ m := by cases abi <;> decide
  have product := Nat.mul_le_mul (Nat.le_of_lt a.width.toNat_lt) (Nat.le_of_lt a.count.toNat_lt)
  have byte := a.offset.toNat_lt
  dsimp only [m]
  simp only [size_byte, Nat.mod_eq_of_lt (show len < 2^abi.bits by omega),
    Nat.mod_eq_of_lt (show 8 < 2^abi.bits by omega),
    Nat.mod_eq_of_lt (show a.width.toNat * a.count.toNat < 2^abi.bits by omega),
    Nat.mod_eq_of_lt (show a.offset.toNat + a.width.toNat * a.count.toNat < 2^abi.bits by omega),
    Nat.mod_eq_of_lt (show 8 * len < 2^abi.bits by omega),
    decide_eq_true_eq,Args.fits,ValueDigits.fits_iff]
  repeat' split
  all_goals first | rfl | omega

end RegScript.CSource.DigitProgram
