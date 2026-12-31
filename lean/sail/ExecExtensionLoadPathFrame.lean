import ExecExtensionLoadPathPlan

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


theorem resume (h : Frame domain v w pc a) (regs : Restores w t)
    (same : ∀ i, base v+3800 ≤ i → i < v 2 → z i = a i) : Frame domain v t pc z := by
  have := h.stack.top
  have := h.stack.upper
  refine ⟨h.stack,(regs 2 (by decide) rfl).trans h.sp,?_,?_⟩
  · exact fun i quiet sp outside =>
      (regs i (by rintro rfl; exact outside (by decide)) quiet).trans (h.fixed i quiet sp outside)
  intro x mem
  have := slots.inside x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.stored x mem)

structure Context (domain : Nat → Prop) (v w : Registers) (pc rowPtr : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 8 = v 10
  row : w 9 = rowPtr

theorem Context.keep (h : Context domain v w pc rowPtr a) (regs : Restores w t)
    (same : ∀ i, base v+3800 ≤ i → i < v 2 → z i = a i) :
    Context domain v t pc rowPtr z :=
  ⟨resume h.toFrame regs same,(regs 8 (by decide) rfl).trans h.machine,
    (regs 9 (by decide) rfl).trans h.row⟩

theorem Context.after (h : Context domain v w pc rowPtr a) (regs : Preserved w t) :
    Context domain v t pc rowPtr a := h.keep (fun i _ q => regs i q) (fun _ _ _ => rfl)

structure Live (domain : Nat → Prop) (v w : Registers) (pc rowPtr : Nat) (m a : RAM) : Prop
    extends Context domain v w pc rowPtr a where
  same : ∀ i, scratch v i → a i = m i

theorem Live.after (h : Live domain v w pc rowPtr m a) (regs : Preserved w t) :
    Live domain v t pc rowPtr m a := ⟨h.toContext.after regs,h.same⟩

theorem Live.keep (h : Live domain v w pc rowPtr m a) (regs : Restores w t)
    (same : ∀ i, scratch v i → z i = a i) : Live domain v t pc rowPtr m z :=
  ⟨h.toContext.keep regs (fun i lo hi => same i (Or.inr (by omega))),
    fun i away => (same i away).trans (h.same i away)⟩

theorem Code.rejecting (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+502) w a)
    (frame : Frame domain v w pc a) (same : ∀ i, scratch v i → a i = m i) :
    Done text domain v pc start m work rowPtr dst data none s :=
  ⟨_,put w 10 0,a,frame.put 10 0 (by decide),rfl,hit.then_tail image (by decide) (code.reject _),same⟩

theorem Code.complete (code : Code (loadLinked text 0) start byte word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+528) w a)
    (live : Context domain v w pc rowPtr a) (room : rowPtr+24 ≤ 2^64) (high : v 2 ≤ rowPtr)
    (depth : w 10 = xs.length / 32) (bound : xs.length ≤ 4096)
    (before : ∀ i, scratch v i → a i =
      Link.moveBytes (receipt v m (bodyCost work (VM.units xs.length))) dst data xs.length i) :
    Done text domain v pc start m work rowPtr dst data (some xs) s := by
  let z := LoadPath.replace a rowPtr (xs.length/32)
  have done : Link.AtPC text domain s (fuel+4) (start+503) (put w 10 1) z := by
    apply hit.then_segment image (by decide)
    rw [code.replace,live.row,depth,
      show rv.plus rowPtr 8 = rowPtr+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus rowPtr 12 = rowPtr+12 from Nat.mod_eq_of_lt (by omega),
      show rv.low (xs.length/32) = xs.length/32 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))
  refine ⟨_,_,z,live.toFrame.keep (.put_reg w 10 1 rfl) ?_,rfl,done,
    fun i away => storedEq _ _ _ (storedEq _ _ _ (before i away))⟩
  intro i lo hi
  unfold z LoadPath.replace
  rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]

theorem pathBytes (found : tx.value 256 index = some xs) :
    xs.length ≤ 4096 ∧ xs.length % 32 = 0 := by
  rw [Link.Transaction.path] at found
  obtain ⟨path,_,eq⟩ := Option.map_eq_some_iff.mp found
  have width (items : List Bytes) (fixed : ∀ h ∈ items, h.length = 32) :
      items.flatten.length = 32 * items.length := by
    induction items with
    | nil => rfl
    | cons x rest ih =>
      rw [List.flatten_cons,List.length_append,fixed x (by simp),ih (fun h mem =>
        fixed h (List.mem_cons_of_mem _ mem)),List.length_cons]
      omega
  have := path.depth
  rw [← eq,width _ path.width]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.LoadPath
