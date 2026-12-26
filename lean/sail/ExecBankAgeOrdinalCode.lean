import ExecBankAgeStore

/-! Branch sites for register and ordinal-relative age operands. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def relativeArgs (alu : Alu) (w : Registers) (i delta : Nat) :=
  let base := alu.plus (w 9) (2^64-delta)
  let t := put (put w 12 i) 14 base
  put t 14 (alu.left base 32)

def differenceArgs (alu : Alu) (w : Registers) (i : Nat) :=
  put (put w 12 i) 9 (alu.plus (w 9) (2^64-128))

structure OrdinalCode (code : List Insn) (start : Nat) : Prop where
  test : ∀ alu w, runSegment code alu 3 (start+414) w =
    let t := put (put w 14 (alu.plus (w 9) (2^64-192))) 12 (alu.plus 0 14)
    if t 12 < t 14 then .tail (address (start+432)) t else .tail (address (start+417)) t
  live : ∀ alu w, runSegment code alu 2 (start+432) w =
    .read 1 (alu.plus (w 10) 65) fun active =>
      let t := put w 12 active
      if active = 0 then .tail (address (start+71)) t else .tail (address (start+434)) t
  sign : ∀ alu w, runSegment code alu 2 (start+434) w =
    let t := put w 12 (alu.left (w 9) 56)
    if alu.signedKey (t 12) < alu.signedKey 0 then .tail (address (start+467)) t
    else .tail (address (start+436)) t
  forward : ∀ alu w, runSegment code alu 4 (start+436) w =
    .read 1 (alu.plus (w 10) 64) fun i =>
      .tail (address (start+245)) (relativeArgs alu w i 64)
  reversed : ∀ alu w, runSegment code alu 2 (start+467) w =
    let t := put w 12 (alu.plus 0 191)
    if t 12 < t 9 then .tail (address (start+505)) t else .tail (address (start+469)) t
  enough : ∀ alu w, runSegment code alu 3 (start+469) w =
    .read 1 (alu.plus (w 10) 64) fun i =>
      let t := differenceArgs alu w i
      if t 9 < t 12 then .tail (address (start+71)) t else .tail (address (start+472)) t
  difference : ∀ alu w, runSegment code alu 1 (start+472) w =
    .tail (address (start+473)) (put w 9 (alu.minus (w 9) (w 12)))
  checkDouble : ∀ alu w, runSegment code alu 3 (start+505) w =
    let t := put (put w 12 (alu.plus (w 9) (2^64-208))) 14 (alu.plus 0 31)
    if t 14 < t 12 then .tail (address (start+71)) t else .tail (address (start+508)) t
  doubled : ∀ alu w, runSegment code alu 5 (start+508) w =
    .read 1 (alu.plus (w 10) 64) fun i =>
      .tail (address (start+245)) (put (relativeArgs alu w i 208) 12 (alu.left i 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
