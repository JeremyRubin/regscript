import RegScript.DequeTrees
import RegScript.Verifier.Programs.Policy
import RegScript.Verifier.Trees
import RegScript.Extensions.Trim
import RegScript.Extensions.TapPath

/-! The source checks cover the complete Clang trees of the bank
operations and field reader. The arithmetic model below starts with
successfully read word operands and the admitted ring bounds. -/
namespace RegScript.Extensions.BankSource

open CSource (Tree)
open RestrictedC.MemoryTree

set_option maxRecDepth 8192

/-- Extension counts use the ordinary numeric operand decoder, with the
same generated body under the extended preprocessor configuration. -/
theorem numeric_source :
    cTree! "policy.c" "numeric_operand" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      RestrictedC.Verifier.Policy.numericOperand.tree false := rfl

theorem word_source :
    cTree! "policy.c" "rs_extension_word" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      fn "rs_extension_word" boolean [("m",machineTy), ("r","Reader *"), ("out","uint64_t *")]
        [ret (call "numeric_operand" boolean [machineTy, "Reader *", "uint64_t *"]
          [machine, arg "r" "Reader *", arg "out" "uint64_t *"])] := rfl

private def regionBit (mask : Nat) :=
  bin "&" u (arg "region" u) (asTy u (lit mask))

private def readWord (name : String) :=
  call "rs_extension_word" boolean [machineTy, "Reader *", "uint64_t *"]
    [machine, arg "r" "Reader *", un "&" "uint64_t *" (refVar name wide)]

private def trimTree : Tree :=
  let id := var "id" u
  let bank := var "bank" bTy
  let first := field bank "->first" word
  let capacity := getField bank "->capacity" word
  let count := field bank "->count" word
  let n := asTy wide (load word count)
  let front := var "front" wide
  let back := var "back" wide
  fn "static trim" boolean [("m",machineTy), ("r","Reader *"), ("region",u)] [
    decl "id" u (regionBit 63),
    test (cmp "||" (regionBit 64) (cmp ">=" id (getField deques "->count" u))) no,
    decl "bank" bTy (un "&" bTy (bankAt deques id)),
    .node "DeclStmt" [.node "VarDecl front:uint64_t" [n],
      .node "VarDecl back:uint64_t" [asTy wide (lit 0)]],
    test (cmp "&&" (neg (regionBit 128))
      (cmp "||" (neg (readWord "front")) (neg (readWord "back")))) no,
    test (cmp "||" (cmp ">" front n) (cmp ">" back (bin "-" wide n front))) no,
    .node "CompoundAssignOperator -=:uint32_t" [count,cCast word (bin "+" wide front back)],
    .node "CompoundAssignOperator +=:uint32_t" [first,cCast word front],
    test (cmp ">=" (load word first) capacity)
      (.node "CompoundAssignOperator -=:uint32_t" [first,capacity]),
    test (neg (load word count)) (bin "=" word first (asTy word (lit 0))),
    yes]

theorem trim_source :
    cTree! "extensions.c" "trim" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] = trimTree := rfl

private def nullBank : Tree :=
  .node "ImplicitCastExpr NullToPointer:DequeBank *" [
    .node "CStyleCastExpr NullToPointer:void *" [lit 0]]

private def hashBankTree : Tree :=
  let id := arg "id" u
  let bank := var "bank" bTy
  let fixed := fun key => cmp "==" (getField bank key u) (asTy u (lit 32))
  .node "FunctionDecl static hash_bank:DequeBank *(Machine *, unsigned int)" [
    .node "ParmVarDecl m:Machine *" [], .node "ParmVarDecl id:unsigned int" [],
    .node "CompoundStmt" [
      test (cmp ">=" id (getField deques "->count" u)) (ret nullBank),
      decl "bank" bTy (un "&" bTy (bankAt deques id)),
      ret (.node "ConditionalOperator:DequeBank *" [
        cmp "&&" (fixed "->width") (fixed "->stride"), bank, nullBank])]]

theorem hash_bank_source :
    cTree! "extensions.c" "hash_bank" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      hashBankTree := rfl

private def verifier := getField machine "->v" "const RsVerifier *"
private def callback :=
  load "_Bool (*)(void *, unsigned int, uint64_t, RsSpan *)"
    (field verifier "->transaction" "_Bool (*const)(void *, unsigned int, uint64_t, RsSpan *)")

private def transaction (selector : Tree) (name : String) : Tree :=
  .node "CallExpr:_Bool" [callback, load "void *" (field verifier "->user" "void *const"),
    selector, var "index" wide, un "&" "RsSpan *" (refVar name span)]

private def enumRef (name : String) : Tree :=
  .node ("DeclRefExpr EnumConstantDecl " ++ name ++ ":int") []

private def spanDecl (name : String) :=
  decl name span (.node "InitListExpr:RsSpan" [
    .node "ImplicitCastExpr NullToPointer:const uint8_t *" [lit 0],
    .node "ImplicitValueInitExpr:size_t" []])

private def txGetTree : Tree :=
  let selector := arg "field" u
  let indexed := cmp ">=" selector (asTy u (enumRef "RS_TX_INPUT_LEAFHASH"))
  let fetch := transaction selector "value"
  let len := getField (refVar "value" span) ".len" size
  let within := cmp "<=" len (asTy size (enumRef "RS_VALUE_BYTES"))
  let put := call "rs_write_value" boolean [machineTy,u,span] [machine, arg "dst" u, var "value" span]
  let ok := cmp "&&" (cmp "&&" callback (asTy "int" fetch)) within
  fn "static txget" boolean [("m",machineTy), ("r","Reader *"), ("dst",u), ("field",u)] [
    decl "index" wide (asTy wide (lit 0)),
    test (cmp "&&" indexed (neg (readWord "index"))) no,
    spanDecl "value",
    ret (truth (cmp "&&" (cmp "&&" ok (asTy "int" (charge len 8))) (asTy "int" put)))]

theorem txget_source :
    cTree! "extensions.c" "txget" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      txGetTree := rfl

private def lookup : Tree :=
  .node "CallExpr:DequeBank *" [
    .node "ImplicitCastExpr FunctionToPointerDecay:DequeBank *(*)(Machine *, unsigned int)" [
      .node "DeclRefExpr FunctionDecl hash_bank:DequeBank *(Machine *, unsigned int)" []],
    machine, asTy u (var "id" byte)]

private def loadPathTree (name : RestrictedC.SizeName) : Tree :=
  let bank := var "bank" bTy
  let id := call "rs_byte" boolean ["Reader *", "uint8_t *"] [
    arg "r" "Reader *", un "&" "uint8_t *" (refVar "id" byte)]
  let capacity := getField bank "->capacity" word
  let fetch := transaction (asTy u (enumRef "RS_TX_INPUT_PATH")) "path"
  let len := getField (refVar "path" span) ".len" size
  let width := asTy size (lit 32)
  let reject := [cmp "<" capacity (asTy word (lit 128)), neg callback, neg fetch,
    cmp ">" len (asTy size (lit 4096)), bin "%" size len width, neg (charge len 8)]
  let dst := bin "+" ptr (getField deques "->arena" ptr) (getField bank "->offset" word)
  let src := getField (refVar "path" span) ".data" cptr
  let copy := call "memcpy" "void *" ["void *","const void *",name.spelling] [
    .node "ImplicitCastExpr BitCast:void *" [dst],
    .node "ImplicitCastExpr BitCast:const void *" [src], len]
  fn "static loadpath" boolean [("m",machineTy), ("r","Reader *")] [
    .node "DeclStmt" [.node "VarDecl id:uint8_t" []],
    .node "DeclStmt" [.node "VarDecl index:uint64_t" []],
    test (cmp "||" (neg id) (neg (readWord "index"))) no,
    decl "bank" bTy lookup,
    spanDecl "path",
    test (reject.foldl (cmp "||") (neg bank)) no,
    test len copy,
    bin "=" word (field bank "->first" word) (asTy word (lit 0)),
    bin "=" word (field bank "->count" word) (cCast word (bin "/" size len width)),
    yes]

theorem loadpath_source :
    ∃ name, cTree! "extensions.c" "loadpath" ["-D_FORTIFY_SOURCE=0", "-DRS_EXTENSIONS"] =
      loadPathTree name := by
  first | exact ⟨.ulong,rfl⟩ | exact ⟨.native,rfl⟩ | exact ⟨.uint,rfl⟩

/-- Short-circuiting the first comparison protects the unsigned subtraction.
Only checked counts reach the narrowing casts. -/
def trimWords (first count capacity : UInt32) (front back : UInt64) : Option (UInt32 × UInt32) := do
  guard (front ≤ count.toUInt64)
  guard (back ≤ count.toUInt64 - front)
  let left := count - (front + back).toUInt32
  let pos := first + front.toUInt32
  let start := if pos ≥ capacity then pos - capacity else pos
  return (if left = 0 then 0 else start, left)

def keptStart (first capacity front left : Nat) :=
  if left = 0 then 0 else Deque.index first front capacity

theorem trim_exact (first count capacity : UInt32) (front back : UInt64)
    (start : first.toNat < capacity.toNat) (fits : count.toNat ≤ capacity.toNat)
    (admitted : capacity.toNat ≤ 520000) :
    (trimWords first count capacity front back).map (fun p => (p.1.toNat, p.2.toNat)) =
      if front.toNat ≤ count.toNat ∧ back.toNat ≤ count.toNat - front.toNat then
        let left := count.toNat - front.toNat - back.toNat
        some (keptStart first.toNat capacity.toNat front.toNat left, left)
      else none := by
  have countExact : count.toUInt64.toNat = count.toNat := by simp
  by_cases pre : front ≤ count.toUInt64
  · have pre' := UInt64.le_iff_toNat_le.mp pre
    have diff := UInt64.toNat_sub_of_le _ _ pre
    by_cases post : back ≤ count.toUInt64 - front
    · have post' := UInt64.le_iff_toNat_le.mp post
      have sum : (front + back).toUInt32.toNat = front.toNat + back.toNat := by
        simp only [UInt64.toNat_toUInt32, UInt64.toNat_add]
        omega
      have left : (count - (front + back).toUInt32).toNat =
          count.toNat - front.toNat - back.toNat := by
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]
        omega
      have pos : (first + front.toUInt32).toNat = first.toNat + front.toNat := by
        simp only [UInt64.toNat_toUInt32, UInt32.toNat_add]
        omega
      have wrap : (if first + front.toUInt32 ≥ capacity then
              first + front.toUInt32 - capacity else first + front.toUInt32).toNat =
          Deque.index first.toNat front.toNat capacity.toNat := by
        unfold Deque.index
        split
        · rename_i h
          rw [UInt32.toNat_sub_of_le _ _ h]
          have := UInt32.le_iff_toNat_le.mp h
          split <;> omega
        · rename_i h
          have := UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp h)
          split <;> omega
      have empty : count - (front + back).toUInt32 = 0 ↔
          count.toNat - front.toNat - back.toNat = 0 := by
        rw [← UInt32.toNat_inj, left]
        rfl
      simp only [trimWords, guard, pre, post, ↓reduceIte, pure, bind, Option.bind_some,
        Option.map_some, empty, left, keptStart]
      split <;> simp [wrap] <;> omega
    · have : ¬back.toNat ≤ count.toNat - front.toNat := by
        rw [UInt64.le_iff_toNat_le] at post
        omega
      simp [trimWords, guard, failure, pre, post, this]
  · have : ¬front.toNat ≤ count.toNat := by simpa [UInt64.le_iff_toNat_le] using pre
    simp [trimWords, guard, failure, pre, this]

/-- Discarding a prefix and suffix never relocates a retained entry, even
when the surviving range straddles the arena's physical ring boundary. -/
theorem retained_slot {first capacity count front back i : Nat}
    (start : first < capacity) (fits : count ≤ capacity) (live : i < count - front - back) :
    Deque.index (keptStart first capacity front (count - front - back)) i capacity =
      Deque.index first (front + i) capacity := by
  rw [keptStart, if_neg (by omega)]
  unfold Deque.index
  split <;> split <;> split <;> omega

/-- The metadata calculation and the executable list model agree on the
new length, every retained value, and its physical location. -/
theorem trim_keeps {xs ys : List Bytes} {first capacity front back : Nat}
    (start : first < capacity) (fits : xs.length ≤ capacity)
    (ok : Trim.trimmed xs front back = some ys) :
    ys.length = xs.length - front - back ∧
    ∀ i, i < ys.length →
      ys[i]? = xs[front + i]? ∧
      Deque.index (keptStart first capacity front ys.length) i capacity =
        Deque.index first (front + i) capacity := by
  have eq : ys = (xs.drop front).take (xs.length - front - back) := by
    by_cases bounds : front ≤ xs.length ∧ back ≤ xs.length - front
    · simpa [Trim.trimmed, guard, bounds, eq_comm] using ok
    · simp [Trim.trimmed, guard, bounds, failure] at ok
  rw [eq]
  have len : ((xs.drop front).take (xs.length - front - back)).length =
      xs.length - front - back := by
    simp only [List.length_take, List.length_drop]
    omega
  rw [len]
  refine ⟨rfl, ?_⟩
  intro i live
  exact ⟨by rw [List.getElem?_take_of_lt live, List.getElem?_drop],
    retained_slot start fits live⟩

/-- A selected path always fits a single contiguous write from physical
slot zero. Its exact byte count divided by 32 becomes the new live count. -/
theorem load_range (p : TxGet.AuthenticatedPath) {offset capacity : Nat}
    (wide : 128 ≤ capacity) (arena : offset + capacity * 32 ≤ 520000) :
    let n := p.siblings.flatten.length
    n ≤ 4096 ∧ n % 32 = 0 ∧ n / 32 = p.siblings.length ∧
      n / 32 ≤ capacity ∧ offset + n ≤ 520000 := by
  obtain ⟨bytes,limit⟩ := TapPath.copy_bound p
  dsimp only
  omega

/-- TAPBRANCH advances by one with wrap after every sibling. -/
def walk (first capacity : Nat) : Nat → Nat
  | 0 => first
  | k+1 =>
    let next := walk first capacity k + 1
    if next = capacity then 0 else next

theorem walk_eq {first capacity k : Nat} (start : first < capacity) (steps : k ≤ capacity) :
    walk first capacity k = Deque.index first k capacity := by
  induction k with
  | zero => simp [walk, Deque.index, start]
  | succ k ih =>
    simp only [walk, ih (by omega), Deque.index]
    split <;> split <;> split <;> omega

theorem tapbranch_read {first capacity offset count k i : Nat} (start : first < capacity)
    (fits : count ≤ capacity) (enough : k ≤ count) (visited : i < k)
    (arena : offset + capacity * 32 ≤ 520000) :
    walk first capacity i = Deque.index first i capacity ∧
    offset + walk first capacity i * 32 + 32 ≤ 520000 := by
  rw [walk_eq start (by omega)]
  exact ⟨rfl, Deque.slot_fits start (by omega) arena⟩

/-- After the last hash, TAPBRANCH commits the same physical range as
trimming k entries from the front. Draining the bank resets its head. -/
theorem tapbranch_commit {first capacity count k : Nat} (start : first < capacity)
    (fits : count ≤ capacity) (enough : k ≤ count) :
    (if count - k = 0 then 0 else walk first capacity k) =
      keptStart first capacity k (count - k) := by
  rw [walk_eq start (by omega), keptStart]

end RegScript.Extensions.BankSource
