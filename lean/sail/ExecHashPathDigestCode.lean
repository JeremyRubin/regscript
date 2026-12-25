import ExecHashFrame

/-! PATH uses the same digest and prefix-copy pattern for the leaf and
  for each level. Only the span count and the saved current pointer differ. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def pathRequest (op : Alu) (w : Registers) (user site : Nat) (leaf : Bool) :=
  let t := put (put w 10 user) 12 (op.plus (w 2) 168)
  let t := put (put t 13 (op.plus 0 (if leaf then 4 else 5))) 14 (op.plus (w 2) 136)
  put (put t 11 (op.plus 0 0)) 1 (address (site+9))

def pathCopyArgs (op : Alu) (w : Registers) (leaf : Bool) :=
  let t := put (put w 10 (op.plus (w 2) 32)) 11 (op.plus (w 2) 136)
  let t := if leaf then put t 22 (op.plus (w 2) 32) else t
  put t 12 (op.plus (w 18) 0)

structure PathDigestArm (code : List Insn) (start site : Nat) (leaf : Bool) : Prop where
  lookup : ∀ op w, runSegment code op 3 site w =
    .read 8 (op.plus (w 9) 8) fun table =>
    .read 8 (op.plus table 40) fun target =>
      let t := put (put w 10 table) 15 target
      if target = 0 then .tail (address (start+353)) t else .tail (address (site+3)) t
  digest : ∀ op w, runSegment code op 6 (site+3) w =
    .read 8 (op.plus (w 10) 0) fun user =>
      dispatch code.length (jalrTarget (w 15) 0) (pathRequest op w user site leaf)
        (runSegment code op 0)
  check : ∀ w, runSegment code rv 1 (site+9) w =
    if w 10 = 0 then .tail (address (start+354)) w else .tail (address (site+10)) w
  setup : ∀ op w, runSegment code op (if leaf then 4 else 3) (site+10) w =
    .tail (address (site+10+(if leaf then 4 else 3))) (pathCopyArgs op w leaf)
  copy : Replay.callTarget code (site+10+(if leaf then 4 else 3)) = some (address 49152)

structure PathDigestCode (code : List Insn) (start : Nat) : Prop where
  level : PathDigestArm code start (start+454) false
  leaf : PathDigestArm code start (start+482) true

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
