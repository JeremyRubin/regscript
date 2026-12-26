import ExecHashRoundsState
import ExecHashRoundsInvoke

/-! Recover the complete digest input, including both appended spans,
  after the counter byte has been written. -/
namespace RegScript.RV64.SailProof.HashOp.Rounds

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc helper fuel i table : Nat} {parts : List Bytes}
  {value seed reply : Bytes} {svc : Link.Services}

theorem Current.input (h : Setup domain svc v pc table m parts seed)
    (cur : Current domain v m a value) (small : i < 256) :
    Link.DigestInput domain (nextRAM v a i) (v 11) (base v)
      (parts ++ [VM.bigEndian i (v 17), value]) := by
  have := h.lo
  have := h.hi
  have := h.high
  have := h.stack.top
  have := h.stack.fits 2
  have room := h.room
  have count := h.count
  have tail : last v = v 11 + 16*parts.length := by rw [last, count]
  have len : (parts ++ [VM.bigEndian i (v 17), value]).length = v 12+2 := by simp [count]
  refine ⟨by rw [len]; omega, by rw [len]; exact h.mapped, by omega,
    fun j lo hi => h.stack.mapped j (by omega) (by omega), .inr (by omega), ?_⟩
  intro j bs found
  by_cases early : j < parts.length
  · rw [List.getElem?_append_left early] at found
    obtain ⟨p, ptr, size, borrow, safe⟩ := h.spans j bs found
    unfold Outside at safe
    have saved := cur.store h i
    refine ⟨p, (read_same _ _ fun k lo hi => saved k (by omega)).trans ptr,
      (read_same _ _ fun k lo hi => saved k (by omega)).trans size,
      borrow.keep (fun k lo hi => saved k (by omega)), ?_⟩
    by_cases empty : bs = []
    · exact .inr (.inr empty)
    have := List.length_pos_iff.mpr empty
    exact (show p+bs.length ≤ base v ∨ base v+32 ≤ p by omega).imp_right Or.inl
  have same : ∀ k, last v ≤ k → k < last v+32 → nextRAM v a i k = a k :=
    fun k lo hi => store_outside _ _ _ _ _ (by omega)
  have index := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.getElem?_append_right (by omega)] at found
  have width : (VM.bigEndian i (v 17)).length = v 17 := by simp [VM.bigEndian]
  by_cases first : j = parts.length
  · subst j
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at found
    subst bs
    rw [← tail]
    exact ⟨_, (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans cur.first,
      (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans
        (cur.width.trans width.symm), cur.counter.bytes small (by omega)
          (fun k lo hi => h.stack.mapped k (by omega) (by omega)), .inr (.inl (Nat.le_refl _))⟩
  rw [show j-parts.length = 1 by omega] at found
  simp at found
  subst bs
  rw [show v 11+16*j = last v+16 by omega, show last v+16+8 = last v+24 by omega]
  obtain ⟨p, ptr, size, span, safe⟩ := cur.state
  by_cases empty : value = []
  · subst value
    exact ⟨p, (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans ptr,
      (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans size,
      span.keep (fun k lo hi => by simp at hi; omega), .inr (.inr rfl)⟩
  have away := safe.imp_right (fun rest => rest.resolve_right empty)
  exact ⟨p, (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans ptr,
    (read_same _ _ fun k lo hi => same k (by omega) (by omega)).trans size,
    span.keep (fun k lo hi => store_outside _ _ _ _ _ (by omega)),
    (show p+value.length ≤ base v ∨ base v+32 ≤ p by omega).imp_right Or.inl⟩

def digest (svc : Link.Services) (v : Registers) (parts : List Bytes) (i : Nat) (value : Bytes) :=
  svc.context.sha256 (parts.flatten ++ VM.bigEndian i (v 17) ++ value)

theorem Current.invoke (h : Setup domain svc v pc table m parts seed)
    (cur : Current domain v m a value) (code : LoopCode (loadLinked text 0) helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+31) w a)
    (active : Active domain v w pc a i) (order : i < v 16) :
    let bytes := digest svc v parts i value
    Link.ThroughServices text domain svc (fun back => ∃ t z, Active domain v t pc z i ∧
      Link.outputRAM (nextRAM v a i) (base v) 32 bytes z ∧
      Link.AtPC text domain back 1 (if bytes.length = 32 then helper+41 else helper+51) t z) s := by
  have := h.stop
  have := h.above
  have safe := h.safe
  unfold Outside at safe
  have saved := cur.store h i
  have field : readLE a 8 (v 10+8) = table :=
    (read_same _ _ fun j lo hi => cur.saved j (by omega)).trans h.field
  have user : readLE (nextRAM v a i) 8 table = svc.user :=
    (read_same _ _ fun j lo hi => saved j (by omega)).trans h.user
  have target : readLE (nextRAM v a i) 8 (table+40) = address svc.digestPC :=
    (read_same _ _ fun j lo hi => saved j (by omega)).trans h.target
  have run := code.invoke (svc := svc) (value := value) image hit active (by omega)
    h.high h.count h.bound h.machine h.fits field h.callbacks h.limit
    (by rw [active.counter]; exact user) (by rw [active.counter]; exact target)
    (by rw [active.counter]; exact cur.input h (by omega))
  rw [active.counter] at run
  exact run.map fun _ ⟨t,z,live,write,_,step⟩ => ⟨t,z,live,write,step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp.Rounds
