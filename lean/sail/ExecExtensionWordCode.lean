import ExecPolicyNumberCode
import ExecExtensionFrame
import RegScript.RV.Transfer

/-! The selector reader and rs_source precede all width checks.
The packed zero selectors take a separate path with no payload load. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Word

noncomputable section

def slots : List (Nat × Nat) := [(1,40), (8,32), (9,24)]

def args (op : Alu) (w : Registers) :=
  let t := put (put (put w 8 (op.plus (w 12) 0)) 12 (op.plus (w 11) 0)) 9 (op.plus (w 10) 0)
  put (put t 11 (op.plus (w 2) 23)) 10 (op.plus (t 12) 0)

def select (op : Alu) (w : Registers) (b : Nat) :=
  put (put (put w 11 b) 12 (op.plus (w 2) 0)) 10 (op.plus (w 9) 0)

def site (start : Nat) : PolicyOp.Number.Site :=
  ⟨start+18, start+29, start+56, start+61, start+64, 23, 0, 10⟩

structure Code (code : List Insn) (start byte source : Nat) : Prop where
  push : ∀ op v, runSegment code op 4 start v =
    let f := op.plus (v 2) (2^64-48)
    Spill.save op v f (.tail (address (start+4)) (put v 2 f)) slots
  setup : ∀ op w, runSegment code op 5 (start+4) w = .tail (address (start+9)) (args op w)
  read : Replay.callTarget code (start+9) = some (address byte)
  available : ∀ w, runSegment code rv 1 (start+11) w =
    if w 10 = 0 then .tail (address (start+65)) w else .tail (address (start+12)) w
  request : ∀ op w, runSegment code op 3 (start+12) w =
    .read 1 (op.plus (w 2) 23) fun b => .tail (address (start+15)) (select op w b)
  call : Replay.callTarget code (start+15) = some (address source)
  present : ∀ w, runSegment code rv 1 (start+17) w =
    if w 10 = 0 then .tail (address (start+65)) w else .tail (address (start+18)) w
  number : PolicyOp.Number.ReadCode code (site start)
  store : ∀ op w, runSegment code op 3 (start+61) w =
    .write 8 (op.plus (w 8) 0) (w 10) (.tail (address (start+65)) (put w 10 (op.plus 0 1)))
  reject : ∀ w, runSegment code rv 1 (start+64) w = .tail (address (start+65)) (put w 10 0)
  pop : Link.Epilogue code (start+65) 48 slots

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Word
