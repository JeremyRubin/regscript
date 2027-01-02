import ExecExtensionTxGetRead

namespace RegScript.RV64.SailProof

noncomputable section

open Verifier

set_option maxRecDepth 1200
set_option maxHeartbeats 400000

namespace Link

theorem ThroughTransaction.bindMemory {text : List Nat} {domain : Nat → Prop} {s : Cpu}
    {tx : Transaction} {post other : Cpu → Prop} (run : ThroughTransaction text domain tx post s)
    (step : ∀ t, post t → ThroughMemory text domain other t) : ThroughTransaction text domain tx other s := by
  cases run with
  | memory exec => exact .memory (exec.bind step)
  | call hit args next =>
    exact .call hit args (fun back t ready mem held status => (next back t ready mem held status).bind step)

end Link

namespace ExtensionOp.TxGet

open WalkBatch

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop}


variable {writer : Nat} {values : UInt8 → Option Bytes}

def Done (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc start : Nat)
    (store : Option Bytes → Bool → RAM → Prop) (value : Option Bytes) (cpu : Cpu) :=
  ∃ n t z ok, Frame domain v t pc z ∧ t 10 = Bool.toNat ok ∧
    Link.AtPC text domain cpu n (start+530) t z ∧ store value ok z

private theorem keepFrame (h : Frame domain v w pc m) (held : Restores w t)
    (same : ∀ i, ExtensionOp.base v+3800 ≤ i → i < v 2 → z i = m i) :
    Frame domain v t pc z := by
  apply (h.put 1 (t 1) (by decide)).keep _ same
  intro i quiet
  by_cases link : i = 1
  · subst i; rfl
  rw [put,if_neg link]
  exact held i link quiet

/-- TXGET now writes directly from the extension frame. Preserve the
caller's spill slots across the host callback and the value writer. -/
theorem Code.execute {store : Option Bytes → Bool → RAM → Prop}
    (code : Code (loadLinked text 0) start word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+81) w m)
    (flag : rv.ltU (w 10) 7 = indexFlag (w 20))
    (frame : Frame domain v w pc m) (above : v 2 ≤ w 18)
    (scratch : Scratch domain w)
    (input : Reader domain w p len)
    (dataIn : OperandReader (w 18) p len m (suffix (w 20) sel bs))
    (words : ReadyWords text domain word byte source w m values)
    (access : ∀ index, operand values (w 20) sel = some index →
      Access text domain tx w p len table data index m)
    (reject : ∀ z, Scope w z m → OperandReader (w 18) p len z bs → store none false z)
    (writerRun : ∀ xs cpu t a, result tx values (w 20) sel = some xs →
      Scope w a m →
      OperandReader (w 18) p len a bs →
      Write text domain cpu w t start writer a data xs →
      Link.ThroughMemory text domain (fun back => ∃ z ok,
        Batch.CallResult text domain back t (start+111) z ok ∧
        (∀ i, t 2 ≤ i → i < v 2 → z i = a i) ∧ store (some xs) ok z) cpu) :
    Link.ThroughTransaction text domain tx
      (Done text domain v pc start store (result tx values (w 20) sel)) s := by
  have := frame.stack.top
  have := frame.sp
  have run := code.run image hit flag scratch input dataIn words access
  refine run.bindMemory ?_
  intro cpu
  cases eq : result tx values (w 20) sel with
  | none =>
    rintro ⟨t,z,same,current,held,zero,n,done⟩
    exact .done ⟨n,t,z,false,keepFrame frame held (fun i lo hi => same i (by omega) (by omega)),
      zero,done,reject z same current⟩
  | some xs =>
    rintro ⟨t,a,same,current,write⟩
    refine (writerRun xs cpu t a eq same current write).map ?_
    rintro back ⟨z,ok,⟨n,u,regs,status,hit⟩,kept,effect⟩
    have sp : t 2 = w 2 := write.held 2 (by decide) rfl
    refine ⟨_,u,z,ok,keepFrame frame (fun i ne q => (regs i q).trans (write.held i ne q)) ?_,
      status,hit.then_tail image (by decide) (code.resume _),effect⟩
    intro i lo hi
    exact (kept i (by omega) hi).trans (same i (by omega) (by omega))

end ExtensionOp.TxGet

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
