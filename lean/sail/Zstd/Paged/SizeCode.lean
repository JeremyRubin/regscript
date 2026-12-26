import Link.Epilogue
import Link.Spills
import RegScript.RV.Transfer

/-! The length query is shared by resident and paged programs.
    It checks the prefix before inspecting the destination pointer. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

noncomputable section

def sizeSlots : List (Nat × Nat) := [(1,40),(8,32)]

def sizeArgs (op : Alu) (v : Registers) (sp : Nat) :=
  let w := put (put v 2 sp) 8 (op.plus (v 12) 0)
  put (put w 10 (op.plus sp 16)) 11 (op.plus sp 8)

def test (op : Alu) (w : Registers) :=
  let size := op.ltU 0 (w 10)
  let dst := op.ltU 0 (w 8)
  put (put (put w 11 size) 12 dst) 11 (op.mask dst size)

structure SizeCode (code : List Insn) (start reader : Nat) : Prop where
  enter : ∀ op v, runSegment code op 8 start v =
    let sp := op.plus (v 2) (2^64-48)
    Spill.save op v sp
      (.write 8 (op.plus sp 16) (v 10) <|
       .write 8 (op.plus sp 24) (v 11) <|
       .tail (address (start+8)) (sizeArgs op v sp)) sizeSlots
  call : Replay.callTarget code (start+8) = some (address reader)
  check : ∀ op w, runSegment code op 4 (start+10) w =
    let v := test op w
    if v 11 = 0 then .tail (address (start+15)) v else .tail (address (start+14)) v
  save : ∀ op w, runSegment code op 1 (start+14) w =
    .write 8 (op.plus (w 8) 0) (w 10) (.tail (address (start+15)) w)
  result : ∀ op w, runSegment code op 1 (start+15) w =
    .tail (address (start+16)) (put w 10 (op.plus (w 11) 0))
  pop : Link.Epilogue code (start+16) 48 sizeSlots

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
