import ExecExtensionLoadPathRow
import ExecExtensionTrimMath

namespace RegScript.RV64.SailProof.ExtensionOp.LoadPath

noncomputable section

open Verifier

set_option maxRecDepth 1200
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {tx : Link.Transaction} {table pcNext fail machine field index src dst data : Nat}
  {post : Cpu → Prop} {work : CSource.Charge.Work}

open WalkBatch CSource.Charge

variable {arena banks pool rowPtr : Nat} {id : UInt8} {b : ReleaseDirectory.Bank}


theorem Code.widthCheck (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+354) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10)
    (pointer : w 9 = pool) (bank : w 10 = id.toNat)
    (plan : Plan text domain tx v m work id index table pool banks arena data b)
    (valid : id.toNat < banks) (input : readLE m 8 (base v+192) = index) :
    Link.ThroughTransaction text domain tx
      (Done text domain v pc start m work (pool + 24 * id.toNat) (arena+b.offset) data
        (result tx id banks index b work)) s := by
  obtain ⟨_,_,desc⟩ := plan.descriptor valid
  have := desc.room
  have bound : b.width < 1024 := Nat.mod_lt _ (by decide)
  have fields (op : Alu) (n : Nat) :
      row op w n 9 = op.plus (w 9) (op.minus (op.left (w 10) 5) (op.left (w 10) 3)) ∧
        row op w n 11 = op.signed 32 n ∧ row op w n 10 = op.plus 0 32 :=
    ⟨rfl,rfl,rfl⟩
  have addressEq (n : Nat) : row rv w n 9 = pool + 24 * id.toNat := by
    rw [(fields rv n).1,pointer,bank,Trim.offset (Nat.lt_of_lt_of_le valid plan.directory.small)
      plan.directory.room]
  let t := row rv w b.width
  have next : Link.AtPC text domain s (fuel+7)
      (if b.width ≠ 32 then start+517 else start+361) t m := by
    apply hit.then_segment image (by decide)
    rw [code.width,addressEq,
      show rv.plus (pool + 24 * id.toNat) 16 = pool + 24 * id.toNat + 16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => desc.mapped k (by omega) (by omega)) desc.width ?_
    dsimp only
    rw [(fields rv b.width).2.1,(fields rv b.width).2.2,
      show rv.signed 32 b.width = b.width from if_pos (by omega)]
    change Link.Reaches _ (if b.width ≠ 32 then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have kept : Frame domain v t pc m := by
    unfold t row
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact frame
  by_cases bad : b.width ≠ 32
  · rw [if_pos bad] at next
    have nope : result tx id banks index b work = none := by simp [result,guard,shape,bad]
    rw [nope]
    exact .memory (.done (code.rejecting image next kept (fun _ _ => rfl)))
  rw [if_neg bad] at next
  have live : Context domain v t pc (pool + 24 * id.toNat) m :=
    ⟨kept,machine,addressEq _⟩
  exact code.strideCheck image next live plan valid (Classical.byContradiction bad) rfl input

theorem Code.run (code : Code (loadLinked text 0) start byte word) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+350) w m)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10)
    (slot : w 20 = base v+3288) (bank : readLE m 1 (base v+3288) = id.toNat)
    (indexArg : readLE m 8 (base v+192) = index)
    (plan : Plan text domain tx v m work id index table pool banks arena data b) :
    Link.ThroughTransaction text domain tx
      (Done text domain v pc start m work (pool + 24 * id.toNat) (arena+b.offset) data
        (result tx id banks index b work)) s := by
  obtain ⟨field,size,mapped,small⟩ := plan.directory.read
  have := frame.stack.top
  have := frame.stack.fits 2
  let t := put (put (put w 9 pool) 10 id.toNat) 11 banks
  have next : Link.AtPC text domain s (fuel+4)
      (if id.toNat ≥ banks then start+517 else start+354) t m := by
    apply hit.then_segment image (by decide)
    rw [code.bank,machine,field,slot,show rv.plus (base v+3288) 0 = base v+3288 from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load plan.directory.field plan.directory.address <|
      Link.Reaches.load (fun k lo hi => frame.stack.mapped k (by omega) (by omega)) bank ?_
    rw [size]
    refine Link.Reaches.load mapped plan.directory.size ?_
    dsimp only
    rw [small]
    change Link.Reaches _ (if id.toNat ≥ banks then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have kept : Frame domain v t pc m := by
    unfold t
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact frame
  by_cases valid : id.toNat < banks
  · rw [if_neg (Nat.not_le.mpr valid)] at next
    exact code.widthCheck image next kept machine rfl rfl plan valid indexArg
  rw [if_pos (Nat.le_of_not_lt valid)] at next
  have nope : result tx id banks index b work = none := by simp [result,guard,valid]
  rw [nope]
  exact .memory (.done (code.rejecting image next kept (fun _ _ => rfl)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.LoadPath
