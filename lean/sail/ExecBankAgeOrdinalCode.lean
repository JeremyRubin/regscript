import ExecBankAgeStore

/-! Branch sites for register and ordinal-relative age operands. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def relativeArgs (alu : Alu) (w : Registers) (i delta : Nat) :=
  let base := alu.plus (w 12) (2^64-delta)
  let t := put (put w 11 i) 12 base
  put t 12 (alu.left base 32)

def differenceArgs (alu : Alu) (w : Registers) (i : Nat) :=
  put (put w 11 i) 12 (alu.plus (w 12) (2^64-128))

structure OrdinalCode (code : List Insn) (start : Nat) : Prop where
  test : ∀ alu w, runSegment code alu 3 (start+361) w =
    let t := put (put w 14 (alu.plus (w 12) (2^64-192))) 11 (alu.plus 0 14)
    if t 11 < t 14 then .tail (address (start+428)) t else .tail (address (start+364)) t
  live : ∀ alu w, runSegment code alu 2 (start+428) w =
    .read 1 (alu.plus (w 10) 73) fun active =>
      let t := put w 11 active
      if active = 0 then .tail (address (start+52)) t else .tail (address (start+430)) t
  sign : ∀ alu w, runSegment code alu 2 (start+430) w =
    let t := put w 11 (alu.left (w 12) 56)
    if alu.signedKey (t 11) < alu.signedKey 0 then .tail (address (start+450)) t
    else .tail (address (start+432)) t
  forward : ∀ alu w, runSegment code alu 4 (start+432) w =
    .read 1 (alu.plus (w 10) 72) fun i =>
      .tail (address (start+193)) (relativeArgs alu w i 64)
  reversed : ∀ alu w, runSegment code alu 2 (start+450) w =
    let t := put w 11 (alu.plus 0 191)
    if t 11 < t 12 then .tail (address (start+510)) t else .tail (address (start+452)) t
  enough : ∀ alu w, runSegment code alu 3 (start+452) w =
    .read 1 (alu.plus (w 10) 72) fun i =>
      let t := differenceArgs alu w i
      if t 12 < t 11 then .tail (address (start+52)) t else .tail (address (start+455)) t
  difference : ∀ alu w, runSegment code alu 1 (start+455) w =
    .tail (address (start+456)) (put w 12 (alu.minus (w 12) (w 11)))
  checkDouble : ∀ alu w, runSegment code alu 3 (start+510) w =
    let t := put (put w 11 (alu.plus (w 12) (2^64-208))) 14 (alu.plus 0 31)
    if t 14 < t 11 then .tail (address (start+52)) t else .tail (address (start+513)) t
  doubled : ∀ alu w, runSegment code alu 5 (start+513) w =
    .read 1 (alu.plus (w 10) 72) fun i =>
      .tail (address (start+193)) (put (relativeArgs alu w i 208) 11 (alu.left i 1))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
