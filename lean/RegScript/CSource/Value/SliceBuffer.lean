import RegScript.CSource.Dispatch.Table
import RegScript.CSource.Value.Parser
import RegScript.ReleaseFieldOps

namespace RegScript.CSource.SliceBuffer
open RestrictedC.Verifier Clang BaseValue VM

set_option maxRecDepth 16384

def imported : {p : Program // Clang.read Value.importedPackedSlice = some p ∧
    Dispatch.lookup "rs_packed_slice" = some p} := by
  let body := Release.value[9]
  have mem : body ∈ Release.value := List.getElem_mem (by decide)
  have all : body ∈ Release.imports :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))
  exact ⟨body.program, Release.value_read _ mem, Dispatch.lookup_import all⟩

private def result : Expr → Bool
  | .convert .array "uint8_t *" (.var "result" "uint8_t[255]") => true
  | _ => false

private def remainder : Expr → Option Nat
  | .op "%" "unsigned int" (.load (.var "bits" "unsigned int"))
      (.convert .integral "unsigned int" (.num n "int")) => some n
  | _ => none

structure StepWidth where
  test : Nat
  partialWidth : Nat
  whole : Nat

private def parseLoop : Stmt → Option StepWidth
  | .block [.forLoop
      (.declare [⟨"i","size_t",some (.load (.var "pad" "size_t")),none,false⟩])
      (.op "<" "int" (.load (.var "i" "size_t"))
        (.convert .integral "size_t" (.load (.dot "width" "uint32_t" (.var "spec" "RsSlice")))))
      (.unary "++" "size_t" (.var "i" "size_t"))
      (.block [
        .declare [⟨"n","unsigned int",some (.cond "unsigned int" test
          n (.convert .integral "unsigned int" (.num w "int"))),
          none,false⟩],
        .eval (.op "=" "uint8_t" (.index "uint8_t" dst (.load (.var "i" "size_t")))
          (.call "uint8_t" (.convert .function _ (.fn "field" _))
            [.load (.var "value" "RsSpan"),.convert .integral "size_t" (.load (.var "offset" "unsigned int")),
              .load (.var "n" "unsigned int")])),
        .eval (.update "+=" "unsigned int" "unsigned int" (.var "offset" "unsigned int")
          (.load (.var "n" "unsigned int"))),
        .eval (.update "-=" "unsigned int" "unsigned int" (.var "bits" "unsigned int")
          (.load (.var "n" "unsigned int")))])] => do
    guard (result dst)
    return ⟨← remainder test,← remainder n,w⟩
  | _ => none

private def byteCopy : Stmt → Bool
  | .block [.branch (.load (.dot "length" "uint32_t" (.var "spec" "RsSlice")))
      (.eval (.call "void *" (.convert .function _ (.fn "memcpy" _))
        [.convert .bit "void *" (.op "+" "uint8_t *" dst (.load (.var "pad" "size_t"))),
         .convert .bit "const void *" (.op "+" "const uint8_t *"
           (.load (.dot "data" "const uint8_t *" (.var "value" "RsSpan")))
           (.load (.dot "start" "uint32_t" (.var "spec" "RsSlice")))),
         .convert .integral "unsigned long"
           (.load (.dot "length" "uint32_t" (.var "spec" "RsSlice")))])) .absent] => result dst
  | _ => false

structure Body where
  unit : Nat
  clear : UInt8
  step : StepWidth

private def parse (p : Program) : Option Body := do
  let .block [_,_,_,_,_,_,_,_,_,_,_,_,
    .declare [⟨"result","uint8_t[255]",none,none,false⟩],
    .declare [⟨"pad","size_t",some (.op "-" "size_t"
      (.convert .integral "size_t" (.load (.dot "width" "uint32_t" (.var "spec" "RsSlice"))))
      (.call "size_t" (.convert .function _ (.fn "units" _))
        [.convert .integral "size_t" (.load (.var "bits" "unsigned int")),
         .convert .integral "size_t" (.num w "int")])),none,false⟩],
    .eval (.call "void *" (.convert .function _ (.fn "memset" _))
      [.convert .bit "void *" dst,.num c "int",.load (.var "pad" "size_t")]),
    .branch (.load (.dot "bytes" "_Bool" (.var "spec" "RsSlice"))) copy bits,
    .ret (.call "_Bool" (.convert .function _ (.fn "rs_write_value" _))
      [.load (.param "m" "Machine *"),.load (.param "dst" "unsigned int"),
       .load (.literal "RsSpan" (.init "RsSpan" [.convert .noop "const uint8_t *" out,
         .convert .integral "size_t" (.load (.dot "width" "uint32_t" (.var "spec" "RsSlice")))]))])] := p.body | none
  guard (result dst && result out && byteCopy copy)
  return ⟨w,c.toUInt8,← parseLoop bits⟩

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
    rw [loop,recovered,emit]
    simp only [show ¬i ≥ width by omega,↓reduceIte,guard,show 0 < 8 by decide,
      true_and,bind,pure,Option.bind_some]
    have ok : 0 < n ∧ n ≤ 8 ∧ n ≤ bits ∧ offset+n ≤ 8*v.length ∧ i < buf.length := by omega
    rw [recovered] at rest
    simpa only [n,byte,List.append_assoc,List.singleton_append,ok,true_and,↓reduceIte,
      Option.bind_some] using rest

end RegScript.CSource.SliceBuffer
