import RegScript.CSource.Dispatch.Table
import RegScript.CSource.Value.Parser
import RegScript.ReleaseFieldOps

namespace RegScript.CSource.SliceBuffer
open RestrictedC.Verifier Clang BaseValue VM

set_option maxRecDepth 16384

def imported : {p : Program // Clang.read Value.importedSlice = some p ∧
    Dispatch.lookup "slice" = some p} := by
  let body := Release.value[1]
  have mem : body ∈ Release.value := List.getElem_mem (by decide)
  have all : body ∈ Release.imports :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))
  exact ⟨body.program, Release.value_read _ mem, Dispatch.lookup_import all⟩

private def result : Expr → Bool
  | .convert .array "uint8_t *" (.var "result" "uint8_t[255]") => true
  | _ => false

private def remainder : Expr → Option Nat
  | .op "%" "size_t" (.load (.var "bits" "size_t"))
      (.convert .integral "size_t" (.num n "int")) => some n
  | _ => none

structure StepWidth where
  test : Nat
  partialWidth : Nat
  whole : Nat

private def parseLoop : Stmt → Option StepWidth
  | .block [.forLoop
      (.declare [⟨"i","size_t",some (.load (.var "padding" "size_t")),none,false⟩])
      (.op "<" "int" (.load (.var "i" "size_t"))
        (.convert .integral "size_t" (.load (.var "width" "uint8_t"))))
      (.unary "++" "size_t" (.var "i" "size_t"))
      (.block [
        .declare [⟨"n","unsigned int",some (.cond "unsigned int" test
          (.cast .integral "unsigned int" n) (.convert .integral "unsigned int" (.num w "int"))),
          none,false⟩],
        .eval (.op "=" "uint8_t" (.index "uint8_t" dst (.load (.var "i" "size_t")))
          (.call "uint8_t" (.convert .function _ (.fn "field" _))
            [.load (.var "value" "RsSpan"),.load (.var "offset" "size_t"),
              .load (.var "n" "unsigned int")])),
        .eval (.update "+=" "size_t" "size_t" (.var "offset" "size_t")
          (.convert .integral "size_t" (.load (.var "n" "unsigned int")))),
        .eval (.update "-=" "size_t" "size_t" (.var "bits" "size_t")
          (.convert .integral "size_t" (.load (.var "n" "unsigned int"))))])] => do
    guard (result dst)
    return ⟨← remainder test,← remainder n,w⟩
  | _ => none

private def parseCopy : Stmt → Option Nat
  | .block [.branch (.load (.var "length" "uint8_t"))
      (.eval (.call "void *" (.convert .function _ (.fn "memcpy" _))
        [.convert .bit "void *" (.op "+" "uint8_t *" dst (.load (.var "padding" "size_t"))),
         .convert .bit "const void *" (.op "+" "const uint8_t *"
           (.load (.dot "data" "const uint8_t *" (.var "value" "RsSpan")))
           (.op "/" "size_t" (.load (.var "offset" "size_t"))
             (.convert .integral "size_t" (.num divisor "int")))),
         .convert .integral "unsigned long" (.load (.var "length" "uint8_t"))])) .absent] => do
    guard (result dst)
    return divisor
  | _ => none

structure Body where
  unit : Nat
  clear : UInt8
  divisor : Nat
  step : StepWidth

private def parse (p : Program) : Option Body := do
  let .block [_,_,_,_,_,_,_,_,_,
    .declare [⟨"padding","size_t",some (.op "-" "size_t"
      (.convert .integral "size_t" (.load (.var "width" "uint8_t")))
      (.call "size_t" (.convert .function _ (.fn "units" _))
        [.load (.var "bits" "size_t"),.convert .integral "size_t" (.num w "int")])),none,false⟩],
    .eval (.call "void *" (.convert .function _ (.fn "memset" _))
      [.convert .bit "void *" dst,.num c "int",.load (.var "padding" "size_t")]),
    .branch (.load (.var "byte_mode" "_Bool")) copy bits,
    .ret (.call "_Bool" (.convert .function _ (.fn "rs_write_value" _))
      [.load (.param "m" "Machine *"),.load (.param "dst" "unsigned int"),
       .load (.literal "RsSpan" (.init "RsSpan" [.convert .noop "const uint8_t *" out,
         .convert .integral "size_t" (.load (.var "width" "uint8_t"))]))])] := p.body | none
  guard (result dst && result out)
  return ⟨w,c.toUInt8,← parseCopy copy,← parseLoop bits⟩

def code := (parse imported.val).get (by rfl)

/-- Each iteration consumes the leading partial field or a full byte.
Check the field and destination before the store and both updates. -/
def loop (step : StepWidth) (v : Bytes) (width i offset bits : Nat) (buf : Bytes) :
    Nat → Option Bytes
  | 0 => if i < width then none else some buf
  | k+1 => do
    if i ≥ width then return buf
    guard (0 < step.test ∧ 0 < step.partialWidth)
    let n := if bits % step.test = 0 then step.whole else bits % step.partialWidth
    guard (0 < n ∧ n ≤ 8 ∧ n ≤ bits ∧ offset+n ≤ 8*v.length ∧ i < buf.length)
    let out := buf.set i (fieldAt v offset n.toUInt8)
    loop step v width (i+1) (offset+n) (bits-n) out k

theorem loop_eq (v : Bytes) (width k i offset bits : Nat) (buf : Bytes)
    (count : units bits = k) (stop : i+k = width) (room : width ≤ buf.length)
    (fits : offset + bits ≤ 8*v.length) :
    loop code.step v width i offset bits buf k =
      some (buf.take i ++ emit v offset bits k ++ buf.drop width) := by
  induction k generalizing i offset bits buf with
  | zero =>
    simp only [Nat.add_zero] at stop
    subst width
    simp [loop,emit]
  | succ k ih =>
    let n := if bits % 8 = 0 then 8 else bits % 8
    have nonzero : 0 < n := by unfold n; split <;> omega
    have bound : n ≤ 8 := by unfold n; split <;> omega
    have splitBits : bits = n + 8*k := by
      unfold units at count
      unfold n; split <;> omega
    have next : units (bits-n) = k := by unfold units; omega
    let byte := fieldAt v offset n.toUInt8
    have slot : i < (buf.set i byte).length := by rw [List.length_set]; omega
    have rest := ih (i+1) (offset+n) (bits-n) (buf.set i byte) next (by omega)
      (by rw [List.length_set]; exact room) (by omega)
    rw [List.take_succ_eq_append_getElem slot,List.take_set_of_le (Nat.le_refl _),
      List.getElem_set_self,List.drop_set_of_lt (by omega)] at rest
    have recovered : code.step = ⟨8,8,8⟩ := rfl
    rw [loop,recovered,emit,ValueSlice.masks]
    simp only [show ¬i ≥ width by omega,↓reduceIte,guard,show 0 < 8 by decide,
      true_and,bind,pure,Option.bind_some]
    have ok : 0 < n ∧ n ≤ 8 ∧ n ≤ bits ∧ offset+n ≤ 8*v.length ∧ i < buf.length := by omega
    rw [recovered] at rest
    simpa only [n,byte,List.append_assoc,List.singleton_append,ok,true_and,↓reduceIte,
      Option.bind_some] using rest

end RegScript.CSource.SliceBuffer
