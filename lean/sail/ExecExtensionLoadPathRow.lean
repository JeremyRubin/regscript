import ExecExtensionLoadPathInvoke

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


theorem Code.capacityCheck (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+363) w m)
    (ctx : Context domain v w pc (pool + 24 * id.toNat) m)
    (plan : Plan text domain tx v m work id index table pool banks arena data b)
    (valid : id.toNat < banks) (width : b.width = 32) (stride : b.stride = 32)
    (input : readLE m 8 (base v+192) = index) :
    Link.ThroughTransaction text domain tx
      (Done text domain v pc start m work (pool + 24 * id.toNat) (arena+b.offset) data
        (result tx id banks index b work)) s := by
  have := ctx.stack.top
  have := ctx.stack.fits 2
  have := plan.high
  obtain ⟨_,_,desc⟩ := plan.descriptor valid
  have := desc.room
  have := desc.small
  let a := storeLE (storeLE m 8 (base v+1240) 0) 8 (base v+1248) 0
  let t := put (put w 10 b.capacity) 11 128
  have keep (k : Nat) (away : scratch v k) : a k = m k := by
    unfold scratch at away
    unfold a
    rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  have cap : readLE a 4 (pool + 24 * id.toNat + 4) = b.capacity :=
    (read_same _ _ (fun k lo hi => keep k (Or.inr (by omega)))).trans desc.capacity
  have next : Link.AtPC text domain s (fuel+5)
      (if b.capacity < 128 then start+517 else start+368) t a := by
    apply hit.then_segment image (by decide)
    rw [code.capacity,ctx.row,ctx.sp,
      show rv.plus (base v) 1240 = base v+1240 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 1248 = base v+1248 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (pool + 24 * id.toNat) 4 = pool + 24 * id.toNat + 4 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl <| Link.Reaches.store rfl <|
      Link.Reaches.load (fun k lo hi => desc.mapped k (by omega) (by omega)) cap ?_
    dsimp only
    rw [show rv.signed 32 b.capacity = b.capacity from if_pos (by omega)]
    change Link.Reaches _ (if b.capacity < 128 then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : Preserved w t :=
    (Preserved.put_reg w 10 b.capacity rfl).trans (.put_reg _ 11 128 rfl)
  have live : Live domain v t pc (pool + 24 * id.toNat) m a :=
    ⟨ctx.keep (fun i _ q => held i q) (fun k lo hi => keep k (Or.inr (by omega))),keep⟩
  by_cases bad : b.capacity < 128
  · rw [if_pos bad] at next
    have nope : result tx id banks index b work = none := by
      simp [result,guard,shape,Nat.not_le.mpr bad]
    rw [nope]
    exact .memory (.done (code.rejecting image next live.toFrame keep))
  rw [if_neg bad] at next
  exact code.query image next live plan valid ⟨width,stride,Nat.le_of_not_lt bad⟩ input

theorem Code.strideCheck (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+361) w m)
    (ctx : Context domain v w pc (pool + 24 * id.toNat) m)
    (plan : Plan text domain tx v m work id index table pool banks arena data b)
    (valid : id.toNat < banks) (width : b.width = 32) (want : w 10 = 32)
    (input : readLE m 8 (base v+192) = index) :
    Link.ThroughTransaction text domain tx
      (Done text domain v pc start m work (pool + 24 * id.toNat) (arena+b.offset) data
        (result tx id banks index b work)) s := by
  obtain ⟨_,_,desc⟩ := plan.descriptor valid
  have := desc.room
  have := desc.limit
  have := Nat.le_mul_of_pos_left b.stride (Nat.lt_of_le_of_lt (Nat.zero_le _) desc.cursor)
  let t := put w 11 b.stride
  have next : Link.AtPC text domain s (fuel+2)
      (if b.stride ≠ 32 then start+517 else start+363) t m := by
    apply hit.then_segment image (by decide)
    rw [code.stride,ctx.row,
      show rv.plus (pool + 24 * id.toNat) 20 = pool + 24 * id.toNat + 20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => desc.mapped k (by omega) (by omega)) desc.stride ?_
    dsimp only
    rw [show rv.signed 32 b.stride = b.stride from if_pos (by omega),want]
    change Link.Reaches _ (if b.stride ≠ 32 then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have live := ctx.after (Preserved.put_reg w 11 b.stride rfl)
  by_cases bad : b.stride ≠ 32
  · rw [if_pos bad] at next
    have nope : result tx id banks index b work = none := by simp [result,guard,shape,bad]
    rw [nope]
    exact .memory (.done (code.rejecting image next live.toFrame (fun _ _ => rfl)))
  rw [if_neg bad] at next
  exact code.capacityCheck image next live plan valid width (Classical.byContradiction bad) input

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.LoadPath
