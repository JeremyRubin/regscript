import ExecShaResumeLoad
import ExecPolicyWriteWordBytes

/-! A nested update may overwrite its own frame and the 104-byte context. The saved arguments, continuation frame and caller bytes remain live. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}

structure Live (domain : Nat → Prop) (v w : Registers) (pc sp : Nat) (base m : RAM)
    (st : Extensions.StreamingSha.State) : Prop extends Frame domain v w pc sp m where
  params : Params v sp m
  writes : Writes sp m base
  state : Update.Context domain m (sp+72) st

theorem Live.put (live : Live domain v w pc sp base m st) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst) :
    Live domain v (RV64.put w i x) pc sp base m st :=
  ⟨live.toFrame.put i x ok,live.params,live.writes,live.state⟩

theorem Live.scratch (live : Live domain v w pc sp base m st)
    (same : ∀ j, j < sp+176 ∨ sp+184 ≤ j → a j = m j) :
    Live domain v w pc sp base a st :=
  ⟨live.toFrame.keep (fun j lo hi => same j (by omega)),
    live.params.keep (fun j lo hi => same j (by omega)),
    fun j free => (same j (by omega)).trans (live.writes j free),
    live.state.keep (fun j lo hi => same j (by omega))⟩

theorem Live.invoke (live : Live domain v w pc sp base m st)
    (code : Update.Code (loadLinked text 0) update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel update w m) (ro : Constants domain base)
    (link : w 1 = address ret) (ctx : w 10 = sp+72)
    (input : w 11 = p) (len : w 12 = xs.length)
    (src : SourceOp.Borrow domain m p xs)
    (safe : xs ≠ [] → Update.Separate (sp-432) (sp+72) p xs.length)
    (bound : st.count+xs.length < 2^64) {post : Cpu → Prop}
    (resume : ∀ back f t a, Link.AtPC text domain back f ret t a →
      Live domain v t pc sp base a (Extensions.StreamingSha.extend st xs) →
      Preserved w t → Link.ThroughMemory text domain post back) :
    Link.ThroughMemory text domain post s := by
  have := live.stack.below
  have args : Update.Args domain w ret m (sp-432) (sp+72) p st xs :=
    ⟨live.stack.nested,link,by rw [live.ptr]; omega,ctx,input,len,
      live.writes.ro live.stack ro,live.state,src,safe,bound⟩
  have result := code.run image hit args
  refine Link.ThroughMemory.bind result ?_
  rintro back ⟨f,t,a,next,regs,state,changed⟩
  have after : Live domain v t pc sp base a (Extensions.StreamingSha.extend st xs) :=
    ⟨live.toFrame.resume (fun j _ => regs j) (fun j lo hi => changed j (by omega) (by omega)),
      live.params.keep (fun j lo hi => changed j (by omega) (by omega)),fun j free =>
        (changed j (by omega) (by omega)).trans (live.writes j free),state⟩
  exact resume back f t a next after regs

structure Table (domain : Nat → Prop) (v : Registers) (base : RAM) (table : Nat)
    (parts : List Bytes) : Prop where
  descriptors : SegmentOp.Descriptors domain base table parts (Outside v)
  mapped : Mapped domain (16*parts.length) table
  above : v 2 ≤ table
  bound : table+16*parts.length+8 < 2^64

theorem Table.tail (data : Table domain v base table (xs::parts)) :
    Table domain v base (table+16) parts := by
  have := data.above
  have room := data.bound
  simp only [List.length_cons] at room
  exact ⟨data.descriptors.tail,fun j lo hi =>
    data.mapped j (by omega) (by simp only [List.length_cons]; omega),by omega,by omega⟩

theorem Table.head (data : Table domain v base table (xs::parts))
    (live : Live domain v w pc sp base m st) :
    ∃ q, readLE m 8 table = q ∧ readLE m 8 (table+8) = xs.length ∧
      SourceOp.Borrow domain m q xs ∧ xs.length ≤ 520 ∧
      (xs ≠ [] → Update.Separate (sp-432) (sp+72) q xs.length) := by
  obtain ⟨q,addr,size,src,len,away⟩ := data.descriptors 0 xs rfl
  have := data.above
  have := live.stack.top
  have same (j : Nat) (lo : table ≤ j) : m j = base j := live.writes j (by omega)
  refine ⟨q,(read_same _ _ (fun j lo hi => same j lo)).trans addr,
    (read_same _ _ (fun j lo hi => same j (by omega))).trans size,
    live.writes.keep live.stack away src,len,?_⟩
  intro ok
  have := List.length_pos_iff.mpr ok
  unfold Outside at away
  rw [live.stack.baseAddr,live.stack.top] at away
  unfold Update.Separate
  omega

theorem Table.lengthSlot (data : Table domain v base table (xs::parts)) :
    Mapped domain 8 (table+8) :=
  fun j lo hi => data.mapped j (by omega) (by simp only [List.length_cons]; omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
