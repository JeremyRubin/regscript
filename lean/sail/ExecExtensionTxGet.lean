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

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}


variable {writer txget : Nat} {values : UInt8 → Option Bytes}

def entry (w : Registers) (start : Nat) :=
  put (put (put (put w 10 (w 8)) 11 (w 18)) 12 (w 9)) 1 (address (start+419))

theorem Route.launch (route : Route (loadLinked text 0) start txget)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+414) w m)
    (frame : Frame domain v w pc m) :
    Link.AtPC text domain s (fuel+3+2) txget (entry w start) m ∧
      Frame domain v (entry w start) pc m := by
  have setup := route.args rv w
  rw [show rv.plus (w 8) 0 = w 8 from Nat.mod_eq_of_lt (hit.fits 8 (by decide)),
    show rv.plus (w 18) 0 = w 18 from Nat.mod_eq_of_lt (hit.fits 18 (by decide)),
    show rv.plus (w 9) 0 = w 9 from Nat.mod_eq_of_lt (hit.fits 9 (by decide))] at setup
  refine ⟨(hit.then_tail image (by decide) setup).then_tail image (by decide)
    (Replay.direct_call route.call _),?_⟩
  unfold entry
  iterate 4 refine Frame.put ?_ _ _ (by decide)
  exact frame

def Done (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc start : Nat)
    (store : Option Bytes → Bool → RAM → Prop) (value : Option Bytes) (cpu : Cpu) :=
  ∃ n t z ok, Frame domain v t pc z ∧ t 10 = Bool.toNat ok ∧
    Link.AtPC text domain cpu n (start+502) t z ∧ store value ok z

theorem Route.done {ok : Bool} {store : Option Bytes → Bool → RAM → Prop}
    (route : Route (loadLinked text 0) start txget) (image : Link.Image text)
    (frame : Frame domain v w pc m) (result : Batch.CallResult text domain s w (start+419) z ok)
    (same : ∀ i, ExtensionOp.base v+3800 ≤ i → i < v 2 → z i = m i) (effect : store value ok z) :
    Done text domain v pc start store value s := by
  obtain ⟨n,t,held,status,done⟩ := result
  exact ⟨_,t,z,ok,frame.keep held same,status,done.then_tail image (by decide) (route.resume _),effect⟩

/-- A successful field follows the ordinary linked value-writer route.
    The caller supplies the register or bank write proof at its actual PC. -/
theorem Route.run {store : Option Bytes → Bool → RAM → Prop}
    (route : Route (loadLinked text 0) start txget)
    (code : Code (loadLinked text 0) txget word writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+414) w m)
    (frame : Frame domain v w pc m) (above : v 2 ≤ w 18) (mac : v 2 ≤ w 8)
    (room : 112 ≤ w 2) (mapped : Mapped domain 112 (w 2-112))
    (input : Reader domain (entry w start) p len)
    (dataIn : OperandReader (w 18) p len m (suffix (w 13) sel bs))
    (words : ReadyWords text domain word byte source (entry w start) m values)
    (access : ∀ index, operand values (w 13) sel = some index →
      Access text domain tx (entry w start) p len table data index m work)
    (reject : ∀ z, Scope (entry w start) z m → OperandReader (w 18) p len z bs → store none false z)
    (writerRun : ∀ xs cpu t a, result tx values (w 13) sel work = some xs →
      Scope (entry w start) a (receipt (entry w start) m (bodyCost work (VM.units xs.length))) →
      OperandReader (w 18) p len a bs →
      Write text domain cpu (entry w start) t (start+419) txget writer a data xs →
      Link.ThroughMemory text domain (fun back => ∃ z ok,
        Batch.CallResult text domain back t (txget+48) z ok ∧
        (∀ i, t 2 ≤ i → i < v 2 → z i = a i) ∧ store (some xs) ok z) cpu) :
    Link.ThroughTransaction text domain tx
      (Done text domain v pc start store (result tx values (w 13) sel work)) s := by
  let u := entry w start
  obtain ⟨launch,active⟩ := route.launch image hit frame
  have stack : Nested.Stack domain u 64 (start+419) := by
    refine ⟨rfl,room,by decide,?_⟩
    change Mapped domain 112 (w 2-64-48)
    rw [Nat.sub_sub]
    exact mapped
  have := frame.stack.top
  have := frame.sp
  have sp : u 2 = w 2 := rfl
  have machine : u 10 = w 8 := rfl
  have rd : u 11 = w 18 := rfl
  have run := code.run (v := u) (sel := sel) (bs := bs) image launch stack input dataIn words access
  refine run.bindMemory ?_
  intro cpu prepared
  change Prepared text domain u (start+419) p len txget writer data m work bs
    (result tx values (w 13) sel work) cpu at prepared
  cases eq : result tx values (w 13) sel work with
  | none =>
    rw [eq] at prepared
    obtain ⟨z,same,current,back⟩ := prepared
    exact .done (route.done image active back (fun i lo hi => same i (by omega) (by omega))
      (reject z same current))
  | some xs =>
    rw [eq] at prepared
    obtain ⟨t,a,same,current,write⟩ := prepared
    refine (writerRun xs cpu t a eq same current write).map ?_
    rintro back ⟨z,ok,returned,kept,effect⟩
    have top := write.stack.top
    have := write.sp
    have result := write.finish code image returned
      (fun i lo hi => kept i lo (by omega))
    refine route.done image active result ?_ effect
    intro i lo hi
    exact (kept i (by omega) hi).trans ((same i (by omega) (by omega)).trans
      (receipt_outside _ _ _ _ (by omega)))

end ExtensionOp.TxGet

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
