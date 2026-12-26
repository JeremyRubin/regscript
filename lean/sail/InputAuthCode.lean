import InputAuth

/-! The pooled gate checks the tick cap and expansion ratio before
  setting up the indirect call. Its first load of the balance is signed. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def limitRegs (op : Alu) (w : Registers) (ticks : Nat) :=
  let t := put w 10 (op.signed 32 ticks)
  put (put t 12 0xf42000) 12 (op.plus 0xf42000 1024)

def expandRegs (op : Alu) (w : Registers) (bytes : Nat) :=
  put (put w 12 bytes) 29 (op.left (w 29) 4)

def authRegs (op : Alu) (w : Registers) (user wire start : Nat) :=
  let t := put (put w 10 user) 8 wire
  let t := put t 11 (op.plus wire 0)
  let t := put (put t 13 (op.plus (w 5) 0)) 15 (op.plus (w 7) 0)
  put (put t 16 (op.plus (w 6) 0)) 1 (address (start+140))

structure AuthCode (code : List Insn) (start : Nat) : Prop where
  pooled : ∀ op w, runSegment code op 5 (start+115) w =
    (.write 8 (op.plus (w 2) 48) (w 10) <|
    .write 8 (op.plus (w 2) 16) (w 16) <|
    .write 8 (op.plus (w 2) 40) (w 15) <|
    .write 8 (op.plus (w 2) 32) (w 12) <|
    if w 15 = 0 then .tail (address (start+129)) w else .tail (address (start+120)) w)
  limit : ∀ op w, runSegment code op 4 (start+120) w =
    .read 4 (op.plus (w 15) 0) fun ticks =>
    let t := limitRegs op w ticks
    if t 12 < t 10 then .tail (address (start+193)) t else .tail (address (start+124)) t
  expand : ∀ op w, runSegment code op 4 (start+124) w =
    .read 8 (op.plus (w 2) 440) fun bytes =>
    .write 8 (op.plus (w 2) 0) (w 29) <|
    let t := expandRegs op w bytes
    if t 29 ≥ bytes then .tail (address (start+131)) t else .tail (address (start+128)) t
  reject : ∀ op w, runSegment code op 1 (start+128) w = .tail (address (start+193)) w
  call : ∀ op w, runSegment code op 9 (start+131) w =
    (.write 8 (op.plus (w 2) 8) (w 11) <|
    .read 8 (op.plus (w 11) 0) fun user =>
    .read 8 (op.plus (w 2) 432) fun wire =>
    .write 8 (op.plus (w 2) 24) (w 12) <|
    dispatch code.length (jalrTarget (w 28) 0) (authRegs op w user wire start)
      (runSegment code op 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
