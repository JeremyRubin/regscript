import RegScript.Zstd.Build.Program

namespace RegScript.Zstd.BuildFse
open RestrictedC.Verifier (Stmt Expr)
open Prefix (checked)

private def cell (name ty : String) : Expr → Bool
  | .dot field t (.index "Z16Entry" (.load (.param "table" "Z16Entry *"))
      (.load (.var "i" "unsigned int"))) => name == field && ty == t
  | _ => false

/-- Recover the two computed expressions. The counter subscript
reads the current symbol, and both stores target that same entry. -/
private def fields : Stmt → Option (Expr × Expr)
  | .forLoop (.declare [⟨"i","unsigned int",some (.convert .integral "unsigned int"
      (.num 0 "int")),none,false⟩])
      (.op "<" "int" (.load (.var "i" "unsigned int"))
        (.convert .unqual "unsigned int" (.var "size" "const unsigned int")))
      (.unary "++" "unsigned int" (.var "i" "unsigned int"))
      (.block [.declare [⟨"state","unsigned int",some (.convert .integral "unsigned int"
        (.post "++" "uint16_t" (.index "uint16_t" (.convert .array "uint16_t *"
          (.var "next" "uint16_t[53]")) (.load symbol)))),none,false⟩],
        .declare [⟨"bits","unsigned int",some width,none,false⟩],
        .eval (.op "=" "uint8_t" bits (.cast .integral "uint8_t" (.load (.var "bits" "unsigned int")))),
        .eval (.op "=" "uint16_t" base (.cast .integral "uint16_t" shift))]) => do
    guard (cell "symbol" "uint8_t" symbol && cell "bits" "uint8_t" bits && cell "base" "uint16_t" base)
    return (width,shift)
  | _ => none

private def eval (log size state : Nat) (bits : Option Nat) : Expr → Option Nat
  | .load (.param "log" "unsigned int") => some log
  | .convert .unqual "unsigned int" (.var "size" "const unsigned int") => some size
  | .load (.var "state" "unsigned int") => some state
  | .load (.var "bits" "unsigned int") => bits
  | .call "unsigned int" (.convert .function "unsigned int (*)(uint32_t)"
      (.fn "floor_log2" "unsigned int (uint32_t)")) [x] => do
    let n ← eval log size state bits x
    guard (0 < n)
    return Native.floorLog2 n
  | .op "<<" "unsigned int" x y => do
    shl (← eval log size state bits x) (← eval log size state bits y)
  | .op "-" "unsigned int" x y => do
    let a ← eval log size state bits x
    let b ← eval log size state bits y
    guard (b ≤ a)
    return a-b
  | _ => none

abbrev Rows := Array Nat × Array Entry

private def row (exprs : Expr × Expr) (log size s : Nat) (acc : Rows) : Option (ForInStep Rows) := do
  let state ← acc.1[s]?
  let next ← checked 16 (state+1)
  let counters := acc.1.setIfInBounds s next
  let bits ← eval log size state none exprs.1
  let width ← checked 8 bits
  let base ← checked 16 (← eval log size state (some bits) exprs.2)
  return .yield (counters,acc.2.push ⟨base,s,width⟩)

/-- Traverse the initialized symbols in table order. Appending an
entry stores the fields at i and leaves later symbols untouched. -/
def complete (loop : Stmt) (log size : Nat) (next : List Nat) (symbols : Array Nat) : Option Table := do
  let exprs ← fields loop
  guard (symbols.size = size ∧ next.length ≤ 53)
  let (_,out) ← forIn symbols (next.toArray,#[]) (row exprs log size)
  return ⟨log,out⟩

private def terms := (fields code.finish).get (by rfl)

def reference (log s : Nat) (acc : Rows) : Option (ForInStep Rows) := do
  let state ← acc.1[s]?
  let bits := log - state.log2
  return .yield (acc.1.setIfInBounds s (state+1),
    acc.2.push ⟨state * 2^bits - 2^log,s,bits⟩)

private theorem scaled {log state : Nat} (pos : 0 < state) (lt : state < 2 * 2^log) :
    state.log2 ≤ log ∧ 2^log ≤ state <<< (log-state.log2) ∧
      state <<< (log-state.log2) < 2 * 2^log := by
  have lower := Nat.log2_self_le (Nat.ne_of_gt pos)
  have upper := Nat.lt_log2_self (n := state)
  have width : state.log2 ≤ log := by
    apply Nat.le_of_not_gt
    intro bad
    have rev := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show log+1 ≤ state.log2 by omega)
    rw [Nat.pow_succ] at rev
    omega
  have low := Nat.mul_le_mul_right (2^(log-state.log2)) lower
  have high := Nat.mul_lt_mul_of_pos_right upper (Nat.two_pow_pos (log-state.log2))
  rw [← Nat.pow_add,Nat.add_sub_of_le width] at low
  rw [← Nat.pow_add,show state.log2+1+(log-state.log2) = log+1 by omega,Nat.pow_succ] at high
  rw [Nat.shiftLeft_eq]
  exact ⟨width,low,by omega⟩

private theorem row_eq {s log state : Nat} {acc : Rows} (hi : log ≤ 9)
    (found : acc.1[s]? = some state) (pos : 0 < state) (lt : state < 2 * 2^log) :
    row terms log (2^log) s acc = reference log s acc := by
  obtain ⟨width,lo,top⟩ := scaled pos lt
  have size : 2^log ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have first : eval log (2^log) state none terms.1 = some (log-state.log2) := by
    change (do
      let k ← (do guard (0 < state); some (Native.floorLog2 state))
      guard (k ≤ log)
      return log-k) = _
    simp [Native.floorLog2_eq pos (by omega),guard,pos,width]
  have second : eval log (2^log) state (some (log-state.log2)) terms.2 =
      some (state * 2^(log-state.log2) - 2^log) := by
    change (do
      let shifted ← shl state (log-state.log2)
      guard (2^log ≤ shifted)
      return shifted-2^log) = _
    have safe : state <<< (log-state.log2) < 2^32 := by omega
    simp only [shl,checked,guard,show log-state.log2 < 32 by omega,safe,lo,↓reduceIte,
      bind,pure,Option.bind_some]
    rw [Nat.shiftLeft_eq]
  rw [Nat.shiftLeft_eq] at top
  simp only [row,reference,found,first,second,checked,show state+1 < 2^16 by omega,
    show log-state.log2 < 2^8 by omega,
    show state * 2^(log-state.log2) - 2^log < 2^16 by omega,↓reduceIte,bind,Option.bind_some]

def Live (log : Nat) (next : Array Nat) (symbols : List Nat) :=
  ∀ s ∈ symbols, ∃ n, next[s]? = some n ∧ 0 < n ∧ n + symbols.length ≤ 2 * 2^log

private theorem rows_eq {log : Nat} (hi : log ≤ 9) (symbols : List Nat) (acc : Rows)
    (live : Live log acc.1 symbols) :
    ∃ result, forIn symbols acc (row terms log (2^log)) = some result ∧
      forIn symbols acc (reference log) = some result := by
  induction symbols generalizing acc with
  | nil => exact ⟨acc,rfl,rfl⟩
  | cons s rest ih =>
    obtain ⟨n,found,pos,room⟩ := live s (by simp)
    have index := (Array.getElem?_eq_some_iff.mp found).choose
    simp only [List.length_cons] at room
    simp only [List.forIn_cons,row_eq hi found pos (by omega),reference,found,bind,pure,Option.bind_some]
    apply ih
    intro x member
    obtain ⟨k,read,positive,bound⟩ := live x (List.mem_cons_of_mem s member)
    simp only [Array.getElem?_setIfInBounds,List.length_cons,if_pos index] at *
    by_cases same : s = x
    · exact ⟨n+1,by rw [if_pos same],by omega,by omega⟩
    · exact ⟨k,by rw [if_neg same]; exact read,positive,by omega⟩

theorem complete_eq {log : Nat} {next : List Nat} {symbols : Array Nat}
    (hi : log ≤ 9) (cap : next.length ≤ 53) (size : symbols.size = 2^log)
    (live : Live log next.toArray symbols.toList) :
    ∃ result, complete code.finish log (2^log) next symbols = some ⟨log,result.2⟩ ∧
      forIn symbols (next.toArray,#[]) (reference log) = some result := by
  obtain ⟨result,ok,ref⟩ := rows_eq hi symbols.toList (next.toArray,#[]) live
  rw [Array.forIn_toList] at ok ref
  refine ⟨result,?_,ref⟩
  have recovered : fields code.finish = some terms := (Option.some_get _).symm
  simp only [complete,recovered,guard,cap,size,and_self,↓reduceIte,pure,bind,Option.bind_some,ok]

end RegScript.Zstd.BuildFse
