import ExecPolicyVerifyCharge

/-! BIP340SCHNORR charges the receipt before checking for a host
  function. The output address is the ninth argument in the RV64 ABI. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

def chargeRegs (op : Alu) (w : Registers) (spent table : Nat) :=
  let t := put (put w 14 (op.signed 32 spent)) 12 table
  put (put t 11 (op.subWord (w 11) (w 10))) 10 (op.plus (t 14) (w 10))

def requestRegs (op : Alu) (w : Registers) (user key sig msg policy : Nat) :=
  let t := put (put (put (put w 10 user) 12 key) 14 sig) 16 msg
  let t := put (put t 11 (op.plus (w 8) 328)) 5 (op.plus (w 2) 543)
  put (put t 17 (op.plus 0 32)) 1 (address (policy+1126))

structure CallCode (code : List Insn) (policy : Nat) : Prop where
  charge : ∀ op w, runSegment code op 6 (policy+1109) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
    .read 8 (op.plus (w 8) 8) fun table =>
      let t := chargeRegs op w spent table
      .write 4 (op.plus (w 8) 16) (op.low (t 10)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 11)) <|
        .tail (address (policy+1115)) t
  query : ∀ op w, runSegment code op 2 (policy+1115) w =
    .read 8 (op.plus (w 12) 64) fun callback =>
      let t := put w 6 callback
      if callback = 0 then .tail (address (policy+987)) t else .tail (address (policy+1117)) t
  call : ∀ op w, runSegment code op 9 (policy+1117) w =
    .read 8 (op.plus (w 12) 0) fun user =>
    .read 8 (op.plus (w 2) 16) fun key =>
    .read 8 (op.plus (w 2) 560) fun sig =>
    .read 8 (op.plus (w 2) 544) fun msg =>
    .write 8 (op.plus (w 2) 0) (op.plus (w 2) 543) <|
    dispatch code.length (jalrTarget (w 6) 0) (requestRegs op w user key sig msg policy)
      (runSegment code op 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
