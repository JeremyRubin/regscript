import RegScript.CSourcePolicyExecNumber
import RegScript.CSourcePolicyExecLiteral
import RegScript.CSourcePolicyExecScalar

namespace RegScript.CSource.PolicyExec.Arithmetic
open VM MixedExec CPolicyArithmetic CPolicyEncode

private def arithLines (one : String) (signBit : Nat) := [
  "static _Bool arithmetic(Machine *m, Reader *r, unsigned int kind, unsigned int dst) {",
  "    RsSpan a, b;",
  "    uint64_t x, y;",
  "    uint8_t high = 0;",
  "    if (kind == P_MUL && (!rs_byte(r, &high) || high > 15 || !debit(m, 1)))",
  "        return 0;",
  "    if (!rs_operand(m, r, &a) || !rs_operand(m, r, &b) || !word(a, &x) || !word(b, &y))",
  "        return 0;",
  "    switch (kind) {",
  "      case P_ADD:",
  "        return put_word(m, dst, x + y);",
  "      case P_SUB:",
  "        return put_word(m, dst, x - y);",
  "      case P_NUMEQUAL:",
  "        return put_word(m, dst, x == y);",
  "      case P_LT:",
  "        return put_word(m, dst, (x ^ (" ++ one ++ " << " ++ toString signBit ++ ")) < (y ^ (" ++ one ++ " << " ++ toString signBit ++ ")));",
  "      case P_MUL:",
  "        return put_word(m, high, product_high(x, y)) && put_word(m, dst, x * y);",
  "      default:",
  "        return 0;",
  "    }",
  "}"]

private def sign : {n : Nat // (["(1ULL)", "(1UL)", "1ULL", "1UL"].any (fun lit =>
    cHandlerLines! "policy.c" "arithmetic" == arithLines lit n)) = true} :=
  ⟨63, by decide +kernel⟩

private def highLines (width : Nat) := [
  "static uint64_t product_high(uint64_t a, uint64_t b) {",
  "    uint64_t al = (uint32_t)a, ah = a >> " ++ toString width ++ ";",
  "    uint64_t bl = (uint32_t)b, bh = b >> " ++ toString width ++ ";",
  "    uint64_t mid = ah * bl + ((al * bl) >> " ++ toString width ++ ");",
  "    return ah * bh + (mid >> " ++ toString width ++ ") + ((al * bh + (uint32_t)mid) >> " ++ toString width ++ ");",
  "}"]

private def width : {n : Nat // cHandlerLines! "policy.c" "product_high" = highLines n} :=
  ⟨32, by decide +kernel⟩

private def high (a b : UInt64) :=
  let sh := width.val.toUInt64
  let al := a.toUInt32.toUInt64
  let ah := a >>> sh
  let bl := b.toUInt32.toUInt64
  let bh := b >>> sh
  let mid := ah * bl + ((al * bl) >>> sh)
  ah * bh + (mid >>> sh) + ((al * bh + mid.toUInt32.toUInt64) >>> sh)

private theorem high_eq (a b : UInt64) : high a b = highWord a b := by
  have shift (x : UInt64) : x >>> width.val.toUInt64 = x / 4294967296 := by
    apply UInt64.toNat.inj
    simp [width, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.toNat_div]
  simp [high, highWord, shift]

inductive Kind where | add | sub | numEqual | lt | mul
  deriving DecidableEq

def Kind.code : Kind → UInt8
  | .add => 4 | .sub => 5 | .numEqual => 6 | .lt => 7 | .mul => 0x20

private def select (kind : UInt8) : Option Kind :=
  if kind.toNat = (cEnumValue! "P_ADD") then some .add
  else if kind.toNat = (cEnumValue! "P_SUB") then some .sub
  else if kind.toNat = (cEnumValue! "P_NUMEQUAL") then some .numEqual
  else if kind.toNat = (cEnumValue! "P_LT") then some .lt
  else if kind.toNat = (cEnumValue! "P_MUL") then some .mul else none

private def low (op : Kind) (x y : UInt64) : UInt64 :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .numEqual => if x == y then 1 else 0
  | .lt => if (x ^^^ (1 <<< sign.val.toUInt64)) < (y ^^^ (1 <<< sign.val.toUInt64)) then 1 else 0
  | .mul => x*y

private theorem low_eq (k : Kind) (x y : UInt64) : low k x y = lowWord k.code x y := by
  cases k <;> first | rfl | skip
  case numEqual => simp [low, Kind.code, lowWord]
  case lt =>
    have h : (x ^^^ (1 <<< (63 : UInt64))) < (y ^^^ (1 <<< (63 : UInt64))) ↔ x.toInt64 < y.toInt64 := Sign.less x y
    simp [low, Kind.code, lowWord, sign, h]

private theorem put_eq (e : Env σ) (s : State σ) (dst : Nat) (v : UInt64)
    {max budget : Nat} (good : Valid e s max budget) :
    Option.Rel (Post e (s.code.unread e.program) max budget) (putWord e s dst v)
      ((view e s).write dst (encodeBits v)) := by
  simpa [putWord, Word.encode_eq] using writeBytes_eq e s dst (encodeBits v) good

private def run (e : Env σ) (s : State σ) (ord : Option UInt8) (dst hi : Nat) (k : Kind) :=
  inputs e s ord true fun left right next => do
    let x ← Number.decode (left.bytes next.cells.memory)
    let y ← Number.decode (right.bytes next.cells.memory)
    let mid ← if k = Kind.mul then putWord e next hi (high x y) else some next
    putWord e mid dst (low k x y)

private def logical (vm : Machine) (ord : Option Nat) (dst hi : Nat) (k : Kind) (a b : UInt8) := do
  let left ← vm.source ord a
  let right ← vm.source ord b
  let x ← Number.decode left
  let y ← Number.decode right
  let mid ← if k = Kind.mul then vm.write hi (encodeBits (highWord x y)) else some vm
  mid.write dst (encodeBits (lowWord k.code x y))

private theorem run_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (dst hi : Nat) (k : Kind)
    (a b : UInt8) (tail : Bytes) {max budget : Nat}
    (good : Valid e s max budget) (wire : s.code.unread e.program = a :: b :: tail) :
    Option.Rel (Post e tail max budget) (run e s ord dst hi k)
      (logical (view e s) (ord.map UInt8.toNat) dst hi k a b) := by
  apply inputs_eq e s ord true a b tail good wire
  intro r x y bx bys endCode valid _ _ ex ey _ _ _
  simp only [ex, ey, high_eq, low_eq]
  cases dx : Number.decode bx with
  | none => exact .none
  | some w =>
    cases dy : Number.decode bys with
    | none => exact .none
    | some z =>
      simp only [bind, Option.bind_some]
      by_cases mul : k = Kind.mul
      · simp only [mul, ↓reduceIte]
        apply relBind (put_eq e {s with code := r} hi _ valid)
        intro mid vm h
        have eq : mid.code.unread e.program = tail := h.1.trans endCode
        simpa only [h.2.2, eq] using put_eq e mid dst (lowWord Kind.mul.code w z) h.2.1
      · simp only [mul, ↓reduceIte]
        simpa only [endCode, view, BaseExec.machine] using
          put_eq e {s with code := r} dst (lowWord k.code w z) valid

private theorem keepsRun (e : Env σ) (s : State σ) (ord : Option UInt8) (dst hi : Nat) (k : Kind) :
    KeepsSpan s (run e s ord dst hi k) := by
  apply keepsInputs
  intro a b t
  apply keepBind; intro x
  apply keepBind; intro y
  by_cases isMul : k = Kind.mul
  · simp only [isMul, ↓reduceIte, bind]
    intro last h
    obtain ⟨mid,m,h⟩ := Option.bind_eq_some_iff.mp h
    exact (keepsWord _ _ _ _ last h).trans (keepsWord _ _ _ _ mid m)
  · simp only [isMul, ↓reduceIte, bind, Option.bind_some]
    exact keepsWord _ _ _ _

def call (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (op : UInt8) := do
  let k ← select op
  if k = Kind.mul then
    let (hi,r) ← s.code.byte? e.program
    guard (hi.toNat ≤ 15)
    let w ← pay 1 s.work
    run e {s with code := r, work := w} ord dst hi.toNat k
  else run e s ord dst 0 k

theorem keeps (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (op : UInt8) :
    KeepsSpan s (call e s ord dst op) := by
  apply keepBind
  intro k
  split
  · intro t h
    simp only [bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨hi,r,read, _, _, w, _, ran⟩ := h
    exact (keepsRun e {s with code := r, work := w} ord dst hi.toNat k t ran).trans (Literal.byteSpan read)
  · exact keepsRun _ _ _ _ _ _

private theorem regular (ctx : Context) (frame : ExecFrame) (offset dst : Nat) (k : Kind)
    (a b : UInt8) (vm : Machine) (ordinary : k ≠ .mul) :
    policy ctx frame offset dst [k.code,a,b] vm = logical vm frame.ordinals.head? dst 0 k a b := by
  cases k <;> simp [Kind.code, policy, logical, Number.decode_eq, CPolicyWord.decode_eq,
    Option.map_eq_bind, bind, Option.bind_assoc, add_eq, sub_eq, eq_eq, lt_eq, ← encode_word] at *

private theorem mul_reference (ctx : Context) (frame : ExecFrame) (offset dst : Nat) (hi a b : UInt8)
    (vm : Machine) : policy ctx frame offset dst [0x20,hi,a,b] vm = ((vm.debit 1).bind fun paid =>
      logical paid frame.ordinals.head? dst hi.toNat .mul a b) := by
  have src (n : Nat) (v : UInt8) : ({vm with work := n}).source frame.ordinals.head? v =
      vm.source frame.ordinals.head? v := rfl
  cases left : vm.source frame.ordinals.head? a with
  | none => simp [policy, logical, Machine.debit, left]; split <;> simp [src,left]
  | some l =>
    cases dx : CPolicyWord.decodeBits l with
    | none =>
      simp [policy, CPolicyWord.decode_eq, logical, Machine.debit, left, dx, Number.decode_eq]
      split <;> simp [src, left, dx]
    | some x =>
      cases right : vm.source frame.ordinals.head? b with
      | none =>
        simp [policy, CPolicyWord.decode_eq, logical, Machine.debit, left, right]
        split <;> simp [src, left, right]
      | some r =>
        cases dy : CPolicyWord.decodeBits r with
        | none =>
          simp [policy, CPolicyWord.decode_eq, logical, Machine.debit, left, right, dy]
          split <;> simp [src, left, right, Number.decode_eq, dy]
        | some y =>
          rw [mul_policy ctx frame offset dst hi a b vm l r x y left right
            (by simp [CPolicyWord.decode_eq, dx]) (by simp [CPolicyWord.decode_eq, dy])]
          unfold Machine.debit
          split <;> simp [logical, Kind.code, src, left, right, Number.decode_eq, dx, dy, ← encode_word]

theorem call_regular (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (k : Kind)
    (a b : UInt8) (tail : Bytes) (frame : ExecFrame) (offset : Nat) {max budget : Nat}
    (good : Valid e s max budget) (wire : s.code.unread e.program = a :: b :: tail)
    (ordinary : k ≠ .mul) (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail max budget) (call e s ord dst k.code)
      (policy e.ctx frame offset dst [k.code,a,b] (view e s)) := by
  have op : select k.code = some k := by cases k <;> rfl
  rw [regular _ _ _ _ _ _ _ _ ordinary, ← ordinal]
  simpa [call, op, ordinary] using run_eq e s ord dst 0 k a b tail good wire

theorem call_mul (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (hi a b : UInt8)
    (tail : Bytes) (frame : ExecFrame) (offset : Nat) {max budget : Nat}
    (good : Valid e s max budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = hi :: a :: b :: tail)
    (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail max budget) (call e s ord dst 0x20)
      (policy e.ctx frame offset dst [0x20,hi,a,b] (view e s)) := by
  have read := PolicyRead.byte_step good.1
  rw [wire] at read
  rw [mul_reference, ← ordinal]
  simp only [call, show select 0x20 = some .mul from rfl, read, List.head?_cons, Option.map_some,
    bind, Option.bind_some, ↓reduceIte]
  by_cases allowed : hi.toNat ≤ 15
  · simp only [guard, allowed, ↓reduceIte, pure, Option.bind_some]
    apply relBind (pay_eq e s 1 good small)
    intro w vm h
    have length := Reader.unread_length good.1
    rw [wire] at length
    have fresh := Reader.skip_live good.1 (n := 1) (by simp at length; omega)
    have rest : (s.code.skip 1).unread e.program = a :: b :: tail := by rw [Reader.unread_skip, wire]; rfl
    rw [← h.2]
    exact run_eq e {s with code := s.code.skip 1, work := w} ord dst hi.toNat .mul a b tail
      ⟨fresh, h.1.2⟩ rest
  · have bad (v : Machine) (bs : Bytes) : v.write hi.toNat bs = none := by
      simp [Machine.write, show ¬hi.toNat < 15 by omega, show hi.toNat ≠ 15 by omega,
        guard, failure, Alternative.failure]
    simp [guard, allowed, failure, Alternative.failure, logical, bad]

end RegScript.CSource.PolicyExec.Arithmetic
