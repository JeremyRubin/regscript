import ExecBaseByte
import ExecPolicyVerifyExit

/-! After the two operand calls JOIN_BITS checks both lengths, loads
  the shift and output width, then rejects shifts above 64. All early
  exits have a zero status in a0 at the common epilogue. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

def JoinScratch (v : Registers) (a m : RAM) :=
  ∀ i, (i < base v+1568 ∨ base v+1584 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

namespace JoinRead

def checked (code : List Insn) (pc exit : Nat) :=
  ∀ op w, runSegment code op 3 pc w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address exit) t else .tail (address (pc+3)) t

end JoinRead

structure JoinRead (code : List Insn) (start byte operand : Nat) : Prop where
  first : ∀ w, runSegment code rv 1 (start+174) w =
    if w 10 = 0 then .tail (address (start+423)) w else .tail (address (start+175)) w
  args : ∀ op w, runSegment code op 3 (start+175) w =
    let t := put (put w 12 (op.plus (w 2) 16)) 10 (op.plus (w 8) 0)
    .tail (address (start+178)) (put t 11 (op.plus (w 18) 0))
  call : Replay.callTarget code (start+178) = some (address operand)
  right : JoinRead.checked code (start+180) (start+423)
  high : ∀ op w, runSegment code op 3 (start+183) w =
    .read 8 (op.plus (w 2) 544) fun len =>
      let t := put (put w 12 len) 11 (op.plus 0 8)
      if t 11 < len then .tail (address (start+423)) t else .tail (address (start+186)) t
  low : ∀ op w, runSegment code op 2 (start+186) w =
    .read 8 (op.plus (w 2) 24) fun len =>
      let t := put w 12 len
      if w 11 < len then .tail (address (start+423)) t else .tail (address (start+188)) t
  shift : ByteCall code (start+188) 1568 byte
  present : ∀ w, runSegment code rv 1 (start+192) w =
    if w 10 = 0 then .tail (address (start+423)) w else .tail (address (start+193)) w
  width : ByteCall code (start+193) 1583 byte
  last : JoinRead.checked code (start+197) (start+423)
  limit : ∀ op w, runSegment code op 3 (start+200) w =
    .read 1 (op.plus (w 2) 1568) fun n =>
      let t := put (put w 11 n) 12 (op.plus 0 64)
      if t 12 < n then .tail (address (start+423)) t else .tail (address (start+203)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
