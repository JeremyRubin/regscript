import RegScript.FourHNativeOutput
import RegScript.FourHNativeToken

set_option linter.unusedSimpArgs false

/-! The C++ driver's bounded output loop. It checks the distance and
remaining room before the disjoint-copy schedule; earlier writes on a
failed decode are unobservable under the public ABI. -/
namespace RegScript.FourHNative
open FourH (Token Distance Recent)
open FourHWire (Read Cursor Code)

private structure DriverLayout where
  a : Nat
  b : Nat
  c : Nat
  shiftThird : Nat
  keepSecond : Nat

private def DriverLayout.cpp (k : DriverLayout) :=
  "bool p2mr_4h_decode(const uint8_t *item, size_t item_size, size_t physical_size, uint8_t *output, size_t output_len) {\n    size_t size;\n    if (!p2mr_4h_size(item, item_size, physical_size, &size) || size != output_len || (size && !output))\n        return false;\n    Bits bits(item, item_size);\n    bits.skip(8 + 22);\n    Code literals, distances;\n    if (!read_tables(bits, literals, distances))\n        return false;\n    unsigned int recent[] = {" ++ toString k.a ++ ", " ++ toString k.b ++ ", " ++ toString k.c ++ "};\n    size_t pos = 0;\n    while (pos < output_len)\n        {\n            const Token token = read_token(bits, literals, distances);\n            if (!bits.valid)\n                return false;\n            if (!token.length) {\n                output[pos++] = uint8_t(token.value);\n                continue;\n            }\n            const unsigned int kind = token.kind;\n            const unsigned int distance = kind ? recent[kind - 1] : token.value;\n            if (distance > pos || token.length > output_len - pos)\n                return false;\n            if (!kind || kind == " ++ toString k.shiftThird ++ ")\n                recent[2] = recent[1];\n            if (kind != " ++ toString k.keepSecond ++ ")\n                recent[1] = recent[0];\n            recent[0] = distance;\n            copy_match(output, pos, token.length, distance);\n            pos += token.length;\n        }\n    return bits.finished();\n}"

private def layout : DriverLayout := ⟨1,2,3,3,1⟩

elab "fourHDriver!" : term => do
  let code ← cppDeclaration "p2mr_4h_decode" (← Lean.getFileName)
  unless code = layout.cpp do throwError "unsupported 4h public decode grammar"
  return Lean.mkConst ``layout

private def driver := fourHDriver!

def initialRecent : Recent := ⟨driver.a, driver.b, driver.c⟩

private def recentStep (r : Recent) (dist : Distance) : Nat × Recent :=
  let (kind, value) := match dist with
    | .new d => (0,d) | .first => (1,r.first) | .second => (2,r.second) | .third => (3,r.third)
  (value, ⟨value, if kind ≠ driver.keepSecond then r.first else r.second,
    if kind = 0 ∨ kind = driver.shiftThird then r.second else r.third⟩)

private theorem recent_eq (r : Recent) (d : Distance) : recentStep r d = FourH.resolve r d := by
  cases d <;> rfl

private def Positive (r : Recent) := 0 < r.first ∧ 0 < r.second ∧ 0 < r.third

private def emit (cap : Nat) (s : Output) : Token Distance → Option Output
  | .literal b =>
    some {s with pos := s.pos+1, buffer := fun i => if i = s.pos then b else s.buffer i}
  | .copy n dist =>
    let (d,r) := recentStep s.recent dist
    if d > s.pos ∨ n > cap-s.pos then none
    else some ⟨nativeSchedule.run s.buffer s.pos d n, s.pos+n, r⟩

private theorem emit_refines {cap : Nat} {s : Output} {t : Token Distance}
    (room : s.pos < cap) (recent : Positive s.recent) (form : TokenForm t) :
    emit cap s t = emitNative cap s t := by
  cases t with
  | literal b => simp [emit, emitNative, room]; rfl
  | copy n dist =>
    simp only [emit, recent_eq, emitNative, TokenForm] at *
    obtain ⟨low,high,valid⟩ := form
    have backed : 0 < (FourH.resolve s.recent dist).1 := by
      cases dist <;> simp_all [FourH.resolve, Positive, DistanceForm]
    by_cases fit : (FourH.resolve s.recent dist).1 ≤ s.pos ∧ s.pos+n ≤ cap
    · have h := fit.1
      have h' : n ≤ cap-s.pos := by omega
      simp [low, high, backed, h, h', fit.2]
    · simp [low, high, backed, fit, show
        (FourH.resolve s.recent dist).1 > s.pos ∨ n > cap-s.pos by omega]

private theorem emitted {cap : Nat} {s u : Output} {t : Token Distance}
    (recent : Positive s.recent) (form : TokenForm t) (ok : emit cap s t = some u) :
    u.pos = s.pos+t.width ∧ Positive u.recent := by
  cases t with
  | literal b => simp [emit] at ok; subst u; exact ⟨rfl,recent⟩
  | copy n d =>
    cases d <;> simp [emit, recentStep, driver, layout] at ok <;>
      obtain ⟨_,rfl⟩ := ok <;> simp_all [Positive, TokenForm, Token.width, DistanceForm]

private theorem finished_all (c : Cursor) :
    (Reader.mk c true).finished = (FourHWire.padding.run' c).isSome := by
  by_cases live : c.bit ≤ c.bytes.size*8
  · exact reader_finished_eq c live
  · have tail : c.bytes.size*8-c.bit=0 := by omega
    have ceil : (c.bit+7)/8 ≠ c.bytes.size := by omega
    change (true && ((c.bit+7)/8 == c.bytes.size) && (peek c 8 == 0)) = _
    simp [ceil, FourHWire.padding, StateT.run', guard, get, getThe, MonadStateOf.get,
      bind, StateT.bind, StateT.get, pure, StateT.pure, failure, Alternative.failure, StateT.failure,
      tail, bits_eq_peek c (by decide : 0 ≤ 25), live]

/-- A successful call returns exactly the initialized prefix in forward
order. The loop's decreasing measure is the remaining output capacity. -/
def runLoop (literal distance : Read Nat) (cap left : Nat) (s : Output) (c : Cursor) :
    Option (List UInt8) := do
  if left = 0 then
    guard ((Reader.mk c true).finished)
    return (history s.buffer s.pos).reverse
  let (t,next) ← tokenFrom literal distance c
  if _h : 0 < t.width ∧ t.width ≤ left then
    runLoop literal distance cap (left-t.width) (← emit cap s t) next
  else none
termination_by left
decreasing_by omega

/-- For starting distances 1, 2 and 3, running the actual token-directed
driver has the same observable result as the proven streaming producer. -/
theorem runLoop_eq (lit dist : Code) (cap left : Nat) (s : Output) (c : Cursor)
    (space : s.pos+left = cap) (recent : Positive s.recent) :
    runLoop (FourHWire.symbol lit) (FourHWire.symbol dist) cap left s c =
      (produce lit dist cap left s c).map Prod.fst := by
  rw [runLoop, produce]
  by_cases endpos : left = 0
  · simp only [if_pos endpos, finished_all]
    unfold StateT.run'
    cases p : FourHWire.padding c <;> simp [guard, p]
  · simp only [if_neg endpos, token_eq, bind, Option.bind_eq_bind]
    cases ht : FourHWire.token lit dist c with
    | none => rfl
    | some q =>
      obtain ⟨t,next⟩ := q
      simp only [Option.bind_some]
      by_cases fits : 0 < t.width ∧ t.width ≤ left
      · simp only [dif_pos fits]
        have shape := token_form (FourHWire.symbol lit) (FourHWire.symbol dist) c next t
          (by rw [token_eq]; exact ht)
        have eq := emit_refines (by omega : s.pos < cap) recent shape
        rw [←eq]
        cases he : emit cap s t with
        | none => rfl
        | some u =>
          have h := emitted recent shape he
          exact runLoop_eq lit dist cap (left-t.width) u next (by omega) h.2
      · simp [fits]
termination_by left
decreasing_by omega

theorem initial_positive : Positive initialRecent := by unfold Positive; decide +kernel

end RegScript.FourHNative
