import InputAuth

/-! The pooled gate checks the tick cap and expansion ratio before
  setting up the indirect call. Its first load of the balance is signed. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def leafRegs (op : Alu) (w : Registers) :=
  put w 13 (op.plus 0 0xdb)

def limitRegs (op : Alu) (w : Registers) (ticks : Nat) :=
  let t := put (put w 19 (op.plus (w 12) 0)) 10 (op.signed 32 ticks)
  put (put t 12 0xf42000) 12 (op.plus 0xf42000 1024)

def expandRegs (op : Alu) (w : Registers) (bytes : Nat) :=
  put (put w 21 bytes) 10 (op.left (w 8) 4)

def authRegs (op : Alu) (w : Registers) (user wire start : Nat) :=
  let t := put (put (put w 20 (op.plus (w 11) 0)) 10 user) 18 wire
  let t := put (put t 11 (op.plus wire 0)) 12 (op.plus (w 21) 0)
  let t := put (put t 13 (op.plus (w 6) 0)) 15 (op.plus (w 7) 0)
  put (put t 16 (op.plus (w 5) 0)) 1 (address (start+157))

structure AuthCode (code : List Insn) (start : Nat) : Prop where
  pooled : ∀ op w, runSegment code op 1 (start+127) w =
    if w 15 = 0 then .tail (address (start+142)) w else .tail (address (start+128)) w
  declared : ∀ op w, runSegment code op 2 (start+128) w =
    let t := leafRegs op w
    if w 9 ≠ t 13 then .tail (address (start+261)) t else .tail (address (start+130)) t
  limit : ∀ op w, runSegment code op 8 (start+130) w =
    (.write 8 (op.plus (w 2) 32) (w 10) <|
    .write 8 (op.plus (w 2) 16) (w 16) <|
    .write 8 (op.plus (w 2) 24) (w 15) <|
    .read 4 (op.plus (w 15) 0) fun ticks =>
    let t := limitRegs op w ticks
    if t 12 < t 10 then .tail (address (start+261)) t else .tail (address (start+138)) t)
  expand : ∀ op w, runSegment code op 3 (start+138) w =
    .read 8 (op.plus (w 2) 432) fun bytes =>
    let t := expandRegs op w bytes
    if t 10 ≥ bytes then .tail (address (start+147)) t else .tail (address (start+141)) t
  reject : ∀ op w, runSegment code op 1 (start+141) w = .tail (address (start+261)) w
  call : ∀ op w, runSegment code op 10 (start+147) w =
    .read 8 (op.plus (w 11) 0) fun user =>
    .read 8 (op.plus (w 2) 424) fun wire =>
    .write 8 (op.plus (w 2) 8) (w 6) <|
    dispatch code.length (jalrTarget (w 28) 0) (authRegs op w user wire start)
      (runSegment code op 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
