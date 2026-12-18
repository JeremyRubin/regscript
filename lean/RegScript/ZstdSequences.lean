import RegScript.ZstdSource
import RegScript.ZstdNativeFse
import RegScript.ZstdBounds
import RegScript.ZstdWord
import RegScript.WordBitTrees

/-! Compact Zstd sequence sections. The three FSE tables and three recent
distances persist across blocks. An empty section changes neither. A bad
repeat distance of zero is rejected before it can become history. -/
namespace RegScript.Zstd

-- Accept only complete decimal array initializers of the declared type.
local elab "seqArray!" kind:str name:str : term => do
  let body ← clangZ16 name.getString (← Lean.getFileName)
  let [_, values] := body.splitOn " = {" | throwError "missing initializer"
  let some xs := ((values.dropEnd 1).toString.splitOn ", ").mapM String.toInt?
    | throwError "expected decimal integers"
  unless body == "static const " ++ kind.getString ++ " " ++ name.getString ++
      "[" ++ toString xs.length ++ "] = {" ++
      String.intercalate ", " (xs.map toString) ++ "}" do
    throwError "unexpected declaration of {name}"
  if kind.getString == "int16_t" then return Lean.toExpr xs
  if xs.any (· < 0) then throwError "negative length code"
  return Lean.toExpr (xs.map Int.toNat)

def llDefault : List Int :=
  [4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1, 1, 1, -1, -1, -1, -1]

theorem llDefault_source :
    seqArray! "int16_t" "LL_DEFAULT" = llDefault := rfl

def ofDefault : List Int :=
  [1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1]

theorem ofDefault_source :
    seqArray! "int16_t" "OF_DEFAULT" = ofDefault := rfl

def mlDefault : List Int :=
  [1, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1]

theorem mlDefault_source :
    seqArray! "int16_t" "ML_DEFAULT" = mlDefault := rfl

def llBits : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
   1, 1, 2, 2, 3, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

theorem llBits_source :
    seqArray! "uint8_t" "LL_BITS" = llBits := rfl

def mlBits : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1,
   2, 2, 3, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

theorem mlBits_source :
    seqArray! "uint8_t" "ML_BITS" = mlBits := rfl

def llBase : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
   12, 13, 14, 15, 16, 18, 20, 22, 24, 28, 32, 40,
   48, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]

theorem llBase_source :
    seqArray! "uint32_t" "LL_BASE" = llBase := rfl

def mlBase : List Nat :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
   31, 32, 33, 34, 35, 37, 39, 41, 43, 47, 51, 59, 67, 83,
   99, 131, 259, 515, 1027, 2051, 4099, 8195, 16387, 32771, 65539]

theorem mlBase_source :
    seqArray! "uint32_t" "ML_BASE" = mlBase := rfl

theorem look_source :
    cTree! "../p2mr-program-compression/z16.c" "look" ["-D_FORTIFY_SOURCE=0"] =
      RestrictedC.lookProgram.tree := rfl

theorem field_source :
    cTree! "../p2mr-program-compression/z16.c" "field" ["-D_FORTIFY_SOURCE=0"] =
      RestrictedC.fieldProgram.tree := rfl

theorem resolve_source :
    cTree! "../p2mr-program-compression/z16.c" "resolve_offset" ["-D_FORTIFY_SOURCE=0"] =
      RestrictedC.resolveProgram.tree := rfl

/-- Each length code follows the preceding code's entire range. -/
private def bases (start : Nat) : List Nat → List Nat
  | [] => []
  | width :: rest => start :: bases (start + 2 ^ width) rest

theorem llBase_eq : llBase = bases 0 llBits := by decide
theorem mlBase_eq : mlBase = bases 3 mlBits := by decide

structure Recent where
  first : Nat
  second : Nat
  third : Nat

abbrev Offset := { n : Nat // 0 < n }

/-- C's index selects an old distance before the in-place shift. The
returned distance is always the new first entry. -/
def resolve (value : Offset) (noLit : Bool) (r : Recent) : Recent :=
  let next := RestrictedC.resolveProgram.eval value.val noLit r.first r.second r.third
  ⟨next.1, next.2.1, next.2.2⟩

/-- Values 1..3 can produce index 3 only in the decrement arm. A
zero result is allowed here and rejected before the next match. -/
theorem resolve_bounds (value : Offset) (noLit : Bool) (r : Recent) (positive : 0 < r.first) :
    let p := RestrictedC.resolveProgram
    let i := p.index value.val noLit
    (value.val ≤ p.repeats → p.firstCode ≤ value.val) ∧
      (i ≠ p.repeats → i < 3) ∧ p.decrement ≤ r.first := by
  have := value.property
  by_cases old : value.val ≤ 3 <;> cases noLit <;>
    simp [RestrictedC.resolveProgram, RestrictedC.OffsetProgram.index, old] <;> omega

/-- Repeat codes select differently when no literals precede the match.
A new distance pushes both older distances down one position. -/
private def wireResolve (value : Offset) (noLit : Bool) (r : Recent) : Recent :=
  let swap : Recent := ⟨r.second, r.first, r.third⟩
  let rotate : Recent := ⟨r.third, r.first, r.second⟩
  if value.val = 1 then if noLit then swap else r
  else if value.val = 2 then if noLit then rotate else swap
  else if value.val = 3 then if noLit then ⟨r.first - 1, r.first, r.second⟩ else rotate
  else ⟨value.val - 3, r.first, r.second⟩

theorem resolve_eq : resolve = wireResolve := by
  funext ⟨v, hv⟩ noLit r
  have h : v = 1 ∨ v = 2 ∨ v = 3 ∨ 3 < v := by omega
  rcases h with rfl | rfl | rfl | h
  · cases noLit <;> rfl
  · cases noLit <;> rfl
  · cases noLit <;> rfl
  · simp [resolve, RestrictedC.resolveProgram, RestrictedC.OffsetProgram.eval,
      RestrictedC.OffsetProgram.index, wireResolve, Nat.not_le.mpr h, show v ≠ 1 by omega,
      show v ≠ 2 by omega, show v ≠ 3 by omega]

/-- Three consecutive fields share one availability check in the decoder.
The individual reads abstract the word used by the implementation. -/
def three (read : ReadBits) (input : ByteArray) (left a b c : Nat) :
    Option (Nat × Nat × Nat × Nat) := do
  guard (a + b + c ≤ left)
  return (read input (left - a) a, read input (left - (a + b)) b,
          read input (left - (a + b + c)) c, left - (a + b + c))

private def wireThree (read : ReadBits) (input : ByteArray) (left a b c : Nat) :
    Option (Nat × Nat × Nat × Nat) := do
  let (x, left) ← field read input left a
  let (y, left) ← field read input left b
  let (z, left) ← field read input left c
  return (x, y, z, left)

theorem three_eq : three = wireThree := by
  funext read input left a b c
  by_cases ha : a ≤ left
  · by_cases hb : b ≤ left - a
    · have hc : c ≤ left - (a + b) ↔ a + b + c ≤ left := by omega
      simp [three, wireThree, field, guard, ha, hb, Nat.sub_sub, hc]
      split <;> rfl
    · have h : ¬ a + b + c ≤ left := by omega
      simp [three, wireThree, field, guard, ha, hb, h]
      rfl
  · have h : ¬ a + b + c ≤ left := by omega
    simp [three, wireThree, field, guard, ha, h]
    rfl

private theorem shifted_field (word used skip width : Nat) :
    lookField ((word <<< used) % 2^64) skip width =
      lookField word (used + skip) width := by
  simp only [lookField, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_assoc, Nat.pow_add]

/-- Feed the updated word through all three calls. This also checks
the left shift that is invisible when observing just one result. -/
private def readThree (word a b c left : Nat) :=
  let (x, afterA) := RestrictedC.fieldProgram.eval (word % 2^64) a
  let (y, afterB) := RestrictedC.fieldProgram.eval afterA b
  let (z, _) := RestrictedC.fieldProgram.eval afterB c
  (x, y, z, left)

private theorem readThree_eq (word a b c left : Nat) :
    readThree word a b c left =
      (lookField word 0 a, lookField word a b, lookField word (a+b) c, left) := by
  simp only [readThree, lookField, RestrictedC.FieldProgram.eval, Nat.pow_zero, Nat.mul_one,
    Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_assoc, Nat.pow_add]

/-- `left` counts the remaining bits after shifting out `used` bits.
A fresh word starts with `used` equal to zero.
The C state transition reloads only past the guaranteed 57 bits. -/
def wordThree (input : ByteArray) (left used a b c : Nat) :
    Option (Nat × Nat × Nat × Nat) := do
  guard (a + b + c ≤ left)
  let word := if used + (a + b + c) > 57 then look input left
              else (look input (left + used) <<< used) % 2^64
  return readThree word a b c (left - (a + b + c))

/-- Independent of the input and the preceding widths. Covers the
initial 9+8+9 state bits, 17+16+16 extra bits, and the subsequent
9+9+8 transition bits, including truncation and zero-width symbols. -/
theorem wordThree_eq (input : ByteArray) (left used a b c : Nat) (fits : a + b + c ≤ 57) :
    wordThree input left used a b c = three bitRead input left a b c := by
  by_cases enough : a + b + c ≤ left
  · simp only [wordThree, three, guard, if_pos enough, readThree_eq]
    split
    · rw [lookField_eq _ _ _ _ (by omega) (by omega),
          lookField_eq _ _ _ _ (by omega) (by omega),
          lookField_eq _ _ _ _ (by omega) (by omega)]
      simp only [Nat.sub_zero, Nat.sub_sub]
    · simp only [shifted_field]
      rw [lookField_eq _ _ _ _ (by omega) (by omega),
          lookField_eq _ _ _ _ (by omega) (by omega),
          lookField_eq _ _ _ _ (by omega) (by omega)]
      simp only [← Nat.sub_sub, Nat.add_sub_cancel, Nat.sub_zero]
  · simp only [wordThree, three, guard, if_neg enough]
    rfl

/-- Both initial states and transitions can fit in a single word. Keep
this fact across block boundaries, including repeats of prior tables. -/
structure SeqTable extends Table where
  logBound : log ≤ 9
  entryBound : ∀ e ∈ entries, e.bits ≤ 9

structure Tables where
  ll : SeqTable
  of : SeqTable
  ml : SeqTable

structure SeqState where
  tables : Option Tables
  recent : Recent

def initialSeq : SeqState := ⟨none, ⟨1, 4, 8⟩⟩
instance : Inhabited SeqState := ⟨initialSeq⟩

abbrev BuildTable := Nat → List Int → Option Table
abbrev ReadTable := ByteArray → Nat → Nat → Option (Table × ByteArray)

def buildChecked (build : BuildTable) (valid : ∀ {log freq t}, build log freq = some t →
    t.log ≤ 9 ∧ ∀ e ∈ t.entries, e.bits ≤ 9) (log : Nat) (freq : List Int) :
    Option SeqTable := do
  let ⟨t, ok⟩ ← (build log freq).attach
  return ⟨t, (valid ok).1, (valid ok).2⟩

def customChecked (custom : ReadTable) (valid : ∀ {input log alphabet t rest},
    custom input log alphabet = some (t, rest) → t.log ≤ 9 ∧ ∀ e ∈ t.entries, e.bits ≤ 9)
    (input : ByteArray) (log alphabet : Nat) : Option (SeqTable × ByteArray) := do
  let ⟨(t, rest), ok⟩ ← (custom input log alphabet).attach
  return (⟨t, (valid ok).1, (valid ok).2⟩, rest)

theorem builtTableBound {log freq t} (ok : buildFse log freq = some t) :
    t.log ≤ 9 ∧ ∀ e ∈ t.entries, e.bits ≤ 9 := by
  obtain ⟨rfl, h, bound⟩ := buildFse_bound ok
  exact ⟨h, fun e he => Nat.le_trans (bound e he) h⟩

def seqBuild := buildChecked buildFse builtTableBound

def seqCustom (read : ReadBits) := customChecked (readFse read) readFse_bound

private def wireBuild := buildChecked wireBuildFse (by
  rw [← buildFse_eq]
  exact builtTableBound)

private def wireCustom (read : ReadBits) := customChecked (wireReadFse read) (by
  rw [← readFse_eq]
  exact readFse_bound)

theorem buildChecked_eq {a b : BuildTable} {ha hb} (eq : a = b) :
    buildChecked a ha = buildChecked b hb := by
  cases eq
  rfl

theorem customChecked_eq {a b : ReadTable} {ha hb} (eq : a = b) :
    customChecked a ha = customChecked b hb := by
  cases eq
  rfl

private theorem seqBuild_eq : seqBuild = wireBuild := buildChecked_eq buildFse_eq

private theorem seqCustom_eq : seqCustom = wireCustom := by
  funext read
  exact customChecked_eq (congrFun readFse_eq read)

structure SequenceOps where
  build : Nat → List Int → Option SeqTable
  custom : ReadBits → ByteArray → Nat → Nat → Option (SeqTable × ByteArray)
  fields : ReadBits → ByteArray → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  update : Offset → Bool → Recent → Recent
  literalBases : List Nat
  matchBases : List Nat

def rleTable (symbol : Nat) : SeqTable :=
  ⟨⟨0, #[⟨0, symbol, 0⟩]⟩, by simp, by simp⟩

def seqTable (ops : SequenceOps) (read : ReadBits) (input : ByteArray)
    (mode alphabet maxLog defaultLog : Nat) (freq : List Int) (prior : Option SeqTable) :
    Option (SeqTable × ByteArray) := do
  match mode with
  | 0 => return (← ops.build defaultLog freq, input)
  | 1 =>
    let symbol ← le input 0 1
    guard (symbol < alphabet)
    return (rleTable symbol, input.extract 1 input.size)
  | 2 => ops.custom read input maxLog alphabet
  | 3 => return (← prior, input)
  | _ => none

structure States where
  ll : Nat
  of : Nat
  ml : Nat

structure Command where
  states : States
  left : Nat
  recent : Recent
  step : ZstdBounds.Sequence

def seqStep (ops : SequenceOps) (read : ReadBits) (input : ByteArray)
    (tables : Tables) (st : States) (left litLeft room : Nat) (recent : Recent)
    (n : Nat) : Option Command := do
  let l ← tables.ll.entries[st.ll]?
  let o ← tables.of.entries[st.of]?
  let m ← tables.ml.entries[st.ml]?
  guard (o.symbol ≤ 17)
  let (x, y, z, left) ← ops.fields read input left o.symbol
    (← mlBits[m.symbol]?) (← llBits[l.symbol]?)
  let offset : Offset := ⟨2 ^ o.symbol + x, Nat.add_pos_left (Nat.pow_pos (by decide)) x⟩
  let length := (← ops.matchBases[m.symbol]?) + y
  let literals := (← ops.literalBases[l.symbol]?) + z
  guard (literals ≤ litLeft ∧ length ≤ room)
  let (st, left) ← if n = 0 then pure (st, left) else do
    let (a, b, c, left) ← ops.fields read input left l.bits m.bits o.bits
    pure (⟨l.base + a, o.base + c, m.base + b⟩, left)
  let recent := ops.update offset (literals == 0) recent
  guard (recent.first ≠ 0)
  return ⟨st, left, recent, ⟨literals, length, recent.first⟩⟩

/-- Sequence count drives the loop even when all three tables are RLE
and a step consumes no bits. Residual literal bytes follow the last match.
The output stage checks each distance against the available history. -/
def seqLoop (ops : SequenceOps) (read : ReadBits) (input : ByteArray)
    (tables : Tables) (st : States) (left litLeft room : Nat) (recent : Recent)
    (acc : List ZstdBounds.Sequence) : Nat → Option (List ZstdBounds.Sequence × SeqState)
  | 0 => do
    guard (left = 0)
    return (acc.reverse, ⟨some tables, recent⟩)
  | n+1 => do
    let cmd ← seqStep ops read input tables st left litLeft room recent n
    seqLoop ops read input tables cmd.states cmd.left (litLeft - cmd.step.literals)
      (room - cmd.step.length) cmd.recent (cmd.step :: acc) n

structure SeqStream where
  input : ByteArray
  tables : Tables
  states : States
  left : Nat
  count : Nat

def seqCount (input : ByteArray) (head : Nat) : Option (Nat × Nat) :=
  if head < 128 then pure (head, 1)
  else if head = 255 then do pure (32512 + (← le input 1 2), 3)
  else do pure ((head - 128) * 256 + (← le input 1 1), 2)

def seqHeader (ops : SequenceOps) (read : ReadBits) (input : ByteArray)
    (litCount limit : Nat) (prior : SeqState) : Option (Option SeqStream) := do
  guard (litCount ≤ limit)
  let head ← le input 0 1
  if head = 0 then
    guard (input.size = 1 ∧ 0 < litCount)
    return none
  let (count, pos) ← seqCount input head
  let room := limit - litCount
  guard (0 < count ∧ count ≤ room / 3)
  let modes ← le input pos 1
  guard (modes % 4 = 0)
  let (ll, tail) ← seqTable ops read (input.extract (pos + 1) input.size)
    (modes / 64) 36 9 6 llDefault (prior.tables.map Tables.ll)
  let (off, tail) ← seqTable ops read tail
    (modes / 16 % 4) 32 8 5 ofDefault (prior.tables.map Tables.of)
  let (ml, tail) ← seqTable ops read tail
    (modes / 4 % 4) 53 9 6 mlDefault (prior.tables.map Tables.ml)
  let (l, o, m, left) ← ops.fields read tail (← startBits tail) ll.log off.log ml.log
  return some ⟨tail, ⟨ll, off, ml⟩, ⟨l, o, m⟩, left, count⟩

def readSequencesWith (ops : SequenceOps) (read : ReadBits) (input : ByteArray)
    (litCount limit : Nat) (prior : SeqState) : Option (List ZstdBounds.Sequence × SeqState) := do
  let some stream ← seqHeader ops read input litCount limit prior | return ([], prior)
  seqLoop ops read stream.input stream.tables stream.states stream.left litCount (limit - litCount)
    prior.recent [] stream.count

def seqOps : SequenceOps := ⟨seqBuild, seqCustom, three, resolve, llBase, mlBase⟩

def readSequences := readSequencesWith seqOps

def wireReadSequences := readSequencesWith
  ⟨wireBuild, wireCustom, wireThree, wireResolve, bases 0 llBits, bases 3 mlBits⟩

/-- Equality includes failures, sequence order, resolved distances and
all history retained for later blocks. No validity hypothesis is needed
on the bytes or the incoming history. -/
theorem readSequences_eq : readSequences = wireReadSequences := by
  rw [readSequences, seqOps, wireReadSequences, seqBuild_eq, seqCustom_eq, three_eq,
    resolve_eq, llBase_eq, mlBase_eq]

-- One zero-bit RLE step selects the second distance. A subsequent block
-- reuses all three tables and inherited distances for two more steps.
#guard (do
  let (steps, state) ← readSequences bitRead ⟨#[1, 0x54, 0, 0, 0, 1]⟩ 0 3 initialSeq
  let (more, _) ← readSequences bitRead ⟨#[2, 0xfc, 1]⟩ 0 6 state
  return (steps ++ more).map ZstdBounds.Sequence.distance : Option _) == some [4, 1, 4]

-- Offset value three without literals subtracts one from the initial
-- distance one. A marker alone cannot make that distance legal.
#guard (readSequences bitRead ⟨#[1, 0x54, 0, 1, 0, 3]⟩ 0 3 initialSeq).isNone

end RegScript.Zstd
