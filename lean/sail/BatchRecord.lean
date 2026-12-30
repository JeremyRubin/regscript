import BatchLoop

/-! Compose ID selection and a complete argument list from
rs_batch_visit entry. The continuation is the definition-order test. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId ReleaseBatch

noncomputable section

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v : Registers} {pc d p len ptr fuel cursors take reader : Nat}
  {n : UInt8} {m : RAM} {bs rest : Bytes} {args : List Arg}

theorem Arguments.scan (start : Arguments text domain s l v pc d fuel m ptr n)
    (code : ArgumentCode text l reader take) (input : Operands domain v d p len m bs)
    (stack : Mapped domain 176 (base v)) (scan : v 13 = 1)
    (bindings : Bindings domain v d cursors m)
    (field : Field domain v 1 (ptr+26)) (arity : readLE m 1 (ptr+26) = n.toNat)
    (valid : readArgs cursors n.toNat bs = some (args, rest)) :
    ∃ t b, Active domain v pc d t b ∧ t 26 = ptr ∧ Operands domain v d p len b rest ∧
      Link.AtPC text domain s (fuel+4+151*n.toNat) (l.start+97) t b ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → b i = m i := by
  obtain ⟨w, live, location, _, hit⟩ := start
  by_cases zero : n.toNat = 0
  · rw [if_pos zero] at hit
    rw [zero, readArgs] at valid
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj valid)
    rw [zero]
    refine ⟨w, m, live, location, input, ?_, fun _ _ _ => rfl⟩
    rw [Nat.mul_zero, Nat.add_zero, show fuel+4 = 2+(fuel+2) by omega]
    exact hit.weaken 2
  rw [if_neg zero] at hit
  have loop : Iteration text domain s l v pc d ptr (fuel+4) n.toNat n w m :=
    ⟨live, location, by rw [hit.1, Nat.zero_add], arity, by rw [if_neg zero]; exact hit.2⟩
  obtain ⟨t, b, done, after, same⟩ := loop.arguments code input stack scan bindings field valid
  exact ⟨t, b, done.live, done.location, after, done.hit, same⟩

/-- The parser and linked scan consume the same complete list,
including the zero-arity case. This stops before testing whether
the selected body lies before the current definition. -/
theorem FromEntry.arguments (run : FromEntry text l)
    (layout : Scan (loadLinked text 0) l) (code : ArgumentCode text l reader take)
    {memory arities tail : Bytes} {r : CSource.Reader} {more : Bool} {id : UInt8} {table : Nat}
    (entry : Ready s v (SailProof.ptr (l.start-36))) (ram : Covers s m domain)
    (h : First domain v m d pc) (sep : Separate v d p r.len)
    (arg : Input domain (fromCaller v d) m memory r p arities.length more)
    (scan : v 13 = 1) (wire : r.unread memory = id :: tail)
    (ordinary : (more && id == 255) = false) (arity : arities[id.toNat]? = some n)
    (bindings : Bindings domain v d cursors m)
    (fields : Arity domain v m d table id n)
    (valid : readArgs cursors n.toNat tail = some (args, rest)) :
    record arities cursors (r.unread memory) =
      some (⟨id.toNat, args⟩, rest) ∧
    ∃ t b, Active domain v pc d t b ∧ t 26 = table + 32 * id.toNat ∧
      Operands domain v d p r.len b rest ∧
      Link.AtPC text domain s (guardSteps v+73+151*n.toNat) (l.start+97) t b ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → b i = m i := by
  obtain ⟨parsed, a, start, pos, same⟩ := run.scan code.uleb.toImage layout entry ram
    h sep arg scan wire ordinary arity fields
  have input := arg.operands sep wire pos same
  obtain ⟨t, b, live, whereAt, suffix, hit, kept⟩ := start.scan code input h.stack scan
    (bindings.keep same) fields.field ((fields.field.read same).trans fields.value) valid
  refine ⟨?_, t, b, live, whereAt, suffix, hit,
    fun i sp rd => (kept i sp rd).trans (same i sp rd)⟩
  rw [parsed, valid]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
