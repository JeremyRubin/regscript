import ExecBankFrame

/-! A short instruction packs its bank in the low nibble. Extended
  PUSH uses bit 6 of the bank byte to select PUSHFRONT. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay.BankSemantics

def front (kind id : Nat) := kind == 0xa2 && (id &&& 64) != 0

def bankId (kind id : Nat) := if front kind id then id &&& 0xbf else id

def opcode (kind id : Nat) :=
  if front kind id then 7 else if kind < 0xa0 then (kind-0x40)/16 else kind-0xa0

theorem valid {kind id : Nat} (range : 64 ≤ kind ∧ kind ≤ 166) : opcode kind id < 8 := by
  unfold opcode
  split
  · decide
  split <;> omega

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay.BankSemantics

namespace RegScript.RV64.SailProof.BankOp

noncomputable section

def shortKind (alu : Alu) (w : Registers) :=
  let offset := alu.plus (w 12) (2^64-64)
  put (put (put w 11 offset) 19 (alu.shift offset 4)) 11 (alu.mask (w 12) 15)

def readKind (alu : Alu) (w : Registers) (ptr id : Nat) :=
  let t := put (put w 14 ptr) 15 (alu.plus (w 11) 1)
  put (put t 11 (alu.plus ptr (w 11))) 11 id

def longKind (alu : Alu) (w : Registers) :=
  let t := put (put w 12 (alu.addWord (w 12) (2^64-160))) 15 (alu.mask (w 11) 64)
  put (put t 14 (alu.plus 0 2)) 19 (alu.plus 0 2)

structure DecodeCode (code : List Insn) (start : Nat) : Prop where
  branch : ∀ alu w, runSegment code alu 3 (start+9) w =
    let t := put (put w 18 (alu.plus (w 11) 0)) 11 (alu.plus 0 159)
    if t 11 < t 12 then .tail (address (start+68)) t else .tail (address (start+12)) t
  shortId : ∀ alu w, runSegment code alu 3 (start+12) w =
    .tail (address (start+15)) (shortKind alu w)
  check : ∀ alu w, runSegment code alu 3 (start+68) w =
    .read 8 (alu.plus (w 18) 8) fun len =>
    .read 8 (alu.plus (w 18) 16) fun pos =>
      let t := put (put w 14 len) 11 pos
      if pos ≠ len then .tail (address (start+82)) t else .tail (address (start+71)) t
  load : ∀ alu w, runSegment code alu 5 (start+82) w =
    .read 8 (alu.plus (w 18) 0) fun ptr =>
    .write 8 (alu.plus (w 18) 16) (alu.plus (w 11) 1) <|
    .read 1 (alu.plus (alu.plus ptr (w 11)) 0) fun b =>
      .tail (address (start+87)) (readKind alu w ptr b)
  flag : ∀ alu w, runSegment code alu 5 (start+87) w =
    let t := longKind alu w
    if t 15 = 0 then .tail (address (start+93)) t else .tail (address (start+92)) t
  front : ∀ alu w, runSegment code alu 1 (start+92) w =
    .tail (address (start+93)) (put w 19 (alu.plus 0 7))
  push : ∀ alu w, runSegment code alu 1 (start+93) w =
    if w 12 = w 14 then .tail (address (start+96)) w else .tail (address (start+94)) w
  regular : ∀ alu w, runSegment code alu 2 (start+94) w =
    .tail (address (start+15)) (put w 19 (alu.plus (w 12) 0))
  masked : ∀ alu w, runSegment code alu 2 (start+96) w =
    .tail (address (start+15)) (put w 11 (alu.mask (w 11) 191))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
