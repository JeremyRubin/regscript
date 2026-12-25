import Link.Image
import RegScript.RVFrame

/-! Lift a standalone leaf contract to a checked link. Both the fetch
proof and the embedding refer to the same bytes. The return address
comes from the actual Sail register and may point outside the image. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

structure Leaf (text : List Nat) (base : Nat) (body : List Nat) : Prop extends Image text where
  linked : embedded (load body 0) (loadLinked text 0) base = true

private theorem reaches_nil {t : Trace} {p : Trace → Prop} (ok : t.reaches [] p) : p t := by
  cases t <;> simp only [Trace.reaches] at ok <;> first | contradiction | exact ok

variable {s : Cpu} {r : Registers} {m : RAM} {domain : Nat → Prop}
  {base pc fuel value : Nat} {events : List Event} {text body : List Nat}

theorem Backed.of_reaches {events : List Event} {t : Trace} {p : Trace → Prop}
    (run : t.reaches events p) (ok : consistent events m)
    (reads : ∀ n a v, Event.read n a v ∈ events → Mapped domain n a) :
    Link.Backed domain t m := by
  induction events generalizing t m with
  | nil => cases t <;> first | contradiction | trivial
  | cons e es ih =>
    have rest : ∀ n a v, Event.read n a v ∈ es → Mapped domain n a :=
      fun n a v h => reads n a v (List.mem_cons_of_mem e h)
    cases e <;> cases t <;> simp only [Trace.reaches] at run <;> try contradiction
    · obtain ⟨rfl, rfl, _, tail⟩ := run
      obtain ⟨val, more⟩ := ok
      rw [Link.Backed, val]
      exact ⟨reads _ _ _ List.mem_cons_self, ih tail more rest⟩
    · obtain ⟨rfl, rfl, rfl, tail⟩ := run
      rw [Link.Backed]
      exact ih tail ok rest

theorem Leaf.invoke (leaf : Leaf text base body) (entry : Ready s r (ptr base))
    (ram : Covers s m domain) (link : r 1 = address pc)
    (proof : (run rv (load body 0) fuel 0 r).matches events value)
    (ok : consistent events m) (mapped : ∀ n a v, Event.read n a v ∈ events → Mapped domain n a) :
    ∃ u, Preserved r u ∧ u 10 = value ∧
      AtPC text domain s fuel pc u (applyStores events m) := by
  let result := fun t => ∃ u, Preserved r u ∧ u 10 = value ∧ t = Trace.tail (address pc) u
  have fits : address pc < 2^64 := by
    obtain ⟨w, eq, _⟩ := entry.gprs 0
    change w.toNat = r 1 at eq
    rw [← link, ← eq]
    exact w.isLt
  let code := loadLinked text 0
  have done (u : Registers) (hold : Preserved r u) (val : u 10 = value) :
      (dispatch code.length (jalrTarget (u 1) 0) u (runSegment code rv 0)).reaches [] result := by
    rw [hold 1 rfl, link, target_aligned fits (by unfold address origin; omega), dispatch_zero]
    exact ⟨u, hold, val, rfl⟩
  obtain ⟨k, pos, bound, path⟩ := compose_steps (finish := fun t => t.reaches [] result)
    (runSegment code rv) (fun _ _ _ => rfl) leaf.linked proof done
  rw [Nat.add_zero] at path
  have all := Trace.prefix_reaches path
  rw [List.append_nil] at all
  have backed := Link.Backed.of_reaches all ok mapped
  obtain ⟨t, final, route⟩ := Trace.drive_prefix path ok
  have valid : result t := reaches_nil final
  obtain ⟨u, hold, val, rfl⟩ := valid
  have step : AtPC text domain s k pc u (applyStores events m) :=
    leaf.toImage.segment pos entry ram ⟨backed, route⟩
  obtain ⟨last, retired, ready⟩ := step
  have full := retired.weaken (fuel-k)
  rw [Nat.sub_add_cancel bound] at full
  exact ⟨u, hold, val, last, full, ready⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
