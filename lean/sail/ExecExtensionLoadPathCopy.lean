import ExecExtensionLoadPathFrame

namespace RegScript.RV64.SailProof.ExtensionOp.LoadPath

noncomputable section

open Verifier

set_option maxRecDepth 1200
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}

open WalkBatch CSource.Charge

variable {arena banks pool rowPtr : Nat} {id : UInt8} {b : ReleaseDirectory.Bank}


structure Copy (domain : Nat → Prop) (v : Registers) (pool arena rowPtr off data : Nat)
    (a : RAM) (xs : Bytes) : Prop where
  machine : Mapped domain 8 (v 10+344)
  machineRoom : v 10+352 ≤ 2^64
  head : readLE a 8 (v 10+344) = pool
  poolSlot : Mapped domain 8 (pool+1584)
  poolRoom : pool+1592 ≤ 2^64
  storage : readLE a 8 (pool+1584) = arena
  rowSlot : Mapped domain 4 rowPtr
  rowRoom : rowPtr+24 ≤ 2^64
  high : v 2 ≤ rowPtr
  offset : readLE a 4 rowPtr = off
  returned : Returned domain a (base v+1240) data xs
  limit : xs.length ≤ 4096
  room : arena+off+4096 ≤ 2^64
  target : Mapped domain 4096 (arena+off)
  separate : arena+off+xs.length ≤ data ∨ data+xs.length ≤ arena+off
  away : arena+off+4096 ≤ base v ∨ v 2 ≤ arena+off

variable {offset : Nat}

theorem Plan.paid (plan : Plan text domain tx v m work id index table pool banks arena data b)
    (valid : id.toNat < banks) (fixed : shape b)
    (live : Live domain v w pc (pool + 24 * id.toNat) m a)
    (found : tx.value 256 index = some xs) (span : Returned domain a (base v+1240) data xs) :
    Copy domain v pool arena (pool + 24 * id.toNat) b.offset data
      (receipt v a (bodyCost work (VM.units xs.length))) xs := by
  let fee := bodyCost work (VM.units xs.length)
  obtain ⟨first,count,row⟩ := plan.descriptor valid
  have := plan.high
  have := plan.apart
  have := plan.machine.above
  have := live.stack.top
  have bound := plan.directory.small
  have overlap (k : Nat) (lo : pool ≤ k) (hi : k < pool+1592) :
      receipt v a fee k = m k :=
    (receipt_outside v a fee k (by omega)).trans (live.same k (Or.inr (by omega)))
  have sp (k : Nat) (hi : k < v 2) : receipt v a fee k = a k :=
    receipt_outside v a fee k (by omega)
  have limit := row.space
  rw [fixed.2.1] at limit
  have := fixed.2.2
  refine ⟨plan.directory.field,plan.machine.room,?_,
    fun i lo hi => plan.directory.mapped i (by omega) (by omega),plan.directory.room,
    (read_same 8 (pool+1584) (fun i lo hi => overlap i (by omega) (by omega))).trans plan.storage,
    fun i lo hi => row.mapped i lo (by omega),row.room,by omega,
    (read_same 4 (pool + 24 * id.toNat) (fun i lo hi => overlap i (by omega) (by omega))).trans row.offset,?_,
    (pathBytes found).1,by omega,plan.target valid fixed,plan.separateData valid fixed xs found,
    plan.outside valid fixed⟩
  · exact (read_same 8 (v 10+344) (fun i lo hi =>
      (receipt_outside v a fee i (by omega)).trans (live.same i (Or.inr (by omega))))).trans
      plan.directory.address
  exact ⟨(read_same 8 (base v+1240) (fun k lo hi => sp k (by omega))).trans span.ptr,
    (read_same 8 (base v+1240+8) (fun k lo hi => sp k (by omega))).trans span.size,
    paidSpan v fee span.value ((plan.span valid fixed).meter xs found)⟩

theorem Code.copyStart (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+393) w a)
    (live : Context domain v w pc rowPtr a)
    (src : Copy domain v pool arena rowPtr offset data a xs) (size : w 12 = xs.length) :
    ∃ u, Link.AtPC text domain s (fuel+5+2) 49152 u a ∧ Context domain v u pc rowPtr a ∧
      Link.CopyCall domain u (start+400) ∧ u 10 = arena+offset ∧ u 11 = data ∧ u 12 = xs.length := by
  have := live.stack.top
  have := live.stack.fits 2
  have := src.machineRoom
  have := src.poolRoom
  have := src.rowRoom
  have := src.room
  have := src.limit
  let t := copying rv w pool arena offset data
  let u := put t 1 (address (start+400))
  have step : Link.AtPC text domain s (fuel+5) (start+398) t a := by
    apply hit.then_segment image (by decide)
    rw [code.copyArgs,live.machine,show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load src.machine src.head ?_
    rw [show rv.plus pool 1584 = pool+1584 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load src.poolSlot src.storage ?_
    rw [live.row,show rv.plus rowPtr 0 = rowPtr from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load src.rowSlot src.offset ?_
    rw [live.sp,show rv.plus (base v) 1240 = base v+1240 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => live.stack.mapped k (by omega) (by omega))
      src.returned.ptr (Link.Reaches.tail _ _ _ _)
  have fields (op : Alu) :
      let r := put (copying op w pool arena offset data) 1 (address (start+400))
      r 10 = op.plus arena offset ∧ r 11 = data ∧ r 12 = w 12 ∧ r 8 = w 8 ∧ r 9 = w 9 :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨dest,input,count,mac,row⟩ := fields rv
  have target : u 10 = arena+offset := dest.trans (Nat.mod_eq_of_lt (by omega))
  have args : u 11 = data := input
  have len : u 12 = xs.length := count.trans size
  have frame : Frame domain v u pc a := by
    unfold u t copying
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  refine ⟨u,step.then_tail image (by decide) (Replay.direct_call code.copy _),
    ⟨frame,mac.trans live.machine,row.trans live.row⟩,?_,target,args,len⟩
  have := src.returned.value.room
  refine ⟨⟨rfl,by rw [target,len];omega,?_,by rw [args,len];omega,?_⟩,?_⟩
  · rw [target,len]
    exact fun i lo hi => src.target i lo (by omega)
  · rw [args,len]
    exact src.returned.value.mapped
  rw [target,args,len]
  exact src.separate

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.LoadPath
