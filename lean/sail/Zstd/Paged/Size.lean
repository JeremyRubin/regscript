import Zstd.Paged.SizeResult

/-! Execute the full z16_size wrapper from its linked entry through
    the return to its caller, including the paged tape checks. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {u v w : Registers}
  {pc fuel : Nat} {body : List Byte}

/-- Keep the public sizeABI expression unfolded so this linked proof
    needs no imports from the interpreter or the C parser. -/
theorem query.entry (base out : Nat) (body : List Byte) :
    query base out body = (do
      let input := if base = 0 then none else some body
      let n := ((input.bind Zstd.Native.readPrefix).map Zstd.Prefix.size).getD 0
      guard (RestrictedC.sizeQuery.accept (n != 0) (out != 0))
      return n) := by
  have check (n : Nat) :
      (if out ≠ 0 ∧ n ≠ 0 then some n else none) =
      (do guard (RestrictedC.sizeQuery.accept (n != 0) (out != 0)); return n) := by
    by_cases a : out = 0 <;> by_cases b : n = 0 <;>
      simp [RestrictedC.sizeQuery,RestrictedC.SizeCheck.accept,guard,a,b,failure,Alternative.failure]
  unfold query prefixResult
  by_cases null : base = 0
  · rw [if_pos null,if_pos null]
    exact check 0
  rw [if_neg null,if_neg null]
  exact check _

private theorem readOtherWord (m : RAM) (p v q : Nat) (apart : p+8 ≤ q ∨ q+8 ≤ p) :
    readLE (storeLE m 8 p v) 8 q = readLE m 8 q :=
  read_same _ _ fun i lo hi => store_outside _ _ _ _ _ (by omega)

private theorem saved (entry : Ready s v (ptr ZstdPC.size))
    (h : SizeInput domain v m body)
    (safe : ∀ i, (i < sp v+8 ∨ sp v+32 ≤ i) → parsed v m body i = before v m i)
    (x : Nat × Nat) (mem : x ∈ sizeSlots) :
    x.2+8 ≤ 48 ∧ Mapped domain 8 (sp v+x.2) ∧ readLE (sizeRAM v m body) 8 (sp v+x.2) = v x.1 := by
  have := h.top
  have bound := (show ∀ y ∈ sizeSlots, 32 ≤ y.2 ∧ y.2+8 ≤ 48 by decide) x mem
  refine ⟨bound.2,fun i lo hi => h.stack i (by omega) (by omega),?_⟩
  have unchanged (i : Nat) (lo : sp v+x.2 ≤ i) (hi : i < sp v+x.2+8) :
      sizeRAM v m body i = before v m i := by
    refine (sizeRAM.outside i ?_).trans (safe _ (by omega))
    by_cases null : v 12 = 0
    · exact .inl (by simp [query,null])
    have := h.dst null
    omega
  rw [read_same _ _ unchanged]
  obtain ⟨ra,era,_⟩ := entry.gprs 0
  obtain ⟨fp,efp,_⟩ := entry.gprs 7
  change ra.toNat = v 1 at era
  change fp.toNat = v 8 at efp
  have raFits : v 1 < 2^64 := by rw [← era]; exact ra.isLt
  have fpFits : v 8 < 2^64 := by rw [← efp]; exact fp.isLt
  simp only [sizeSlots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> simp (disch := omega) only [before,read_store,readOtherWord]

theorem zstdSize (entry : Ready s v (ptr ZstdPC.size)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : SizeInput domain v m body) :
    let answer := query (v 10) (v 12) body
    let a := sizeRAM v m body
    (∀ n, answer = some n → readLE a 8 (v 12) = n) ∧
    (∀ i, (i < sp v+8 ∨ v 2 ≤ i) → (answer = none ∨ i < v 12 ∨ v 12+8 ≤ i) → a i = m i) ∧
    ∃ t, Preserved v t ∧ t 10 = (if answer.isSome then 1 else 0) ∧
      Link.AtPC Verifier.text domain s 101 pc t a := by
  intro answer a
  obtain ⟨safe,w,keep,stack,dst,value,checked⟩ := sizeCall entry ram h
  obtain ⟨result,u,regs,base,flag,epilogue⟩ := sizeTest checked h keep stack dst value
  have := h.top
  obtain ⟨word,eq,_⟩ := entry.gprs 1
  change word.toNat = v 2 at eq
  have small : v 2 < 2^64 := by rw [← eq]; exact word.isLt
  have code : SizeCode (loadLinked Verifier.text 0) ZstdPC.size ZstdPC.readPrefix := zstd_size
  have fixed (i : Nat) (quiet : volatile i = false) (ne : i ≠ 2)
      (free : i ∉ sizeSlots.map Prod.fst) : u i = v i := by
    simp [sizeSlots] at free
    exact regs i free.1 ne free.2 quiet
  obtain ⟨t,preserved,val,done⟩ := code.pop.run verifier_image epilogue (by rw [base,h.top])
    small link (by decide) (by decide) (by decide) fixed (by rw [base]; exact saved entry h safe)
  refine ⟨result,?_,t,preserved,val.trans flag,done⟩
  intro i away dst
  exact (sizeRAM.outside i dst).trans ((safe i (by omega)).trans (before.outside h (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
