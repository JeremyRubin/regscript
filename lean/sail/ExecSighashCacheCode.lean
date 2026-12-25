import ExecDigitsWrite
import WalkExecAllSighashCache

/-! Instruction cuts for the site comparison, cache lookup, optional
  host call and digest pointer passed to the shared base writer. -/
namespace RegScript.RV64.SailProof.BaseOp.Sighash

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def atPosition (op : Alu) (w : Registers) (data pos program : Nat) :=
  let t := put (put (put w 10 data) 11 pos) 12 program
  let t := put t 10 (op.plus data pos)
  let t := put t 10 (op.minus (t 10) program)
  put t 12 (op.addWord (t 10) (2^64-2))

def tested (op : Alu) (w : Registers) :=
  let t := put w 11 (op.plus 0 1)
  let t := put t 18 (op.leftWord (t 11) (w 19))
  put t 10 (op.mask (w 10) (t 18))

def payload (op : Alu) (w : Registers) :=
  let t := put w 19 (op.left (w 19) 5)
  let t := put t 19 (op.plus (w 8) (t 19))
  put (put t 12 (op.plus (t 19) 101)) 13 (op.plus 0 32)

def request (op : Alu) (w : Registers) (user start : Nat) :=
  let t := put (put w 10 user) 11 (op.left (w 19) 5)
  let t := put t 11 (op.plus (w 8) (t 11))
  let t := put t 13 (op.plus (t 11) 101)
  put (put t 11 (op.mask (w 14) 255)) 1 (address (start+547))

structure CacheCode (code : List Insn) (start : Nat) : Prop where
  position : ∀ op w, runSegment code op 6 (start+492) w =
    .read 8 (op.plus (w 18) 0) fun data =>
    .read 8 (op.plus (w 18) 16) fun pos =>
    .read 8 (op.plus (w 8) 80) fun program =>
      .tail (address (start+498)) (atPosition op w data pos program)
  compare : ∀ op w, runSegment code op 2 (start+498) w =
    .read 4 (op.plus (w 8) 96) fun site =>
      let t := put w 10 (op.signed 32 site)
      if t 10 ≠ w 12 then .tail (address (start+502)) t else .tail (address (start+500)) t
  matchesSite : ∀ op w, runSegment code op 2 (start+500) w =
    .read 1 (op.plus (w 8) 100) fun mask =>
      .tail (address (start+505)) (put w 10 mask)
  reset : ∀ op w, runSegment code op 3 (start+502) w =
    (.write 4 (op.plus (w 8) 96) (op.low (w 12)) <|
    .write 1 (op.plus (w 8) 100) (op.byte 0) <|
      .tail (address (start+505)) (put w 10 (op.plus 0 0)))
  lookup : ∀ op w, runSegment code op 4 (start+505) w =
    let t := tested op w
    if t 10 = 0 then .tail (address (start+538)) t else .tail (address (start+509)) t
  writer : ∀ op w, runSegment code op 4 (start+509) w =
    .tail (address (start+513)) (payload op w)
  table : ∀ op w, runSegment code op 3 (start+538) w =
    .read 8 (op.plus (w 8) 8) fun table =>
    .read 8 (op.plus table 32) fun callback =>
      let t := put (put w 10 table) 15 callback
      if callback = 0 then .tail (address (start+825)) t else .tail (address (start+541)) t
  invokeHost : ∀ op w, runSegment code op 6 (start+541) w =
    .read 8 (op.plus (w 10) 0) fun user =>
      dispatch code.length (jalrTarget (w 15) 0) (request op w user start)
        (runSegment code op 0)
  status : ∀ w, runSegment code rv 1 (start+547) w =
    if w 10 = 0 then .tail (address (start+826)) w else .tail (address (start+548)) w
  publish : ∀ op w, runSegment code op 4 (start+548) w =
    .read 1 (op.plus (w 8) 100) fun mask =>
      let t := put (put w 10 mask) 10 (op.join mask (w 18))
      .write 1 (op.plus (w 8) 100) (op.byte (t 10)) <|
        .tail (address (start+509)) t

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
