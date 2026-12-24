import RegScript.CSourceDeclaredBody

namespace RegScript.CSource.DeclaredBody

/-- A successful native admission exposes only backed slices from the
original directory and the two declaration debits. -/
theorem admission_of_native {scratch : Driver.Scratch} {program : Bytes} {ticks : Nat}
    {a : ReleaseDirectory.Scanned Def}
    (admitted : ReleaseDirectory.checkedRows (definition scratch) ticks program = some a) :
    ∃ cost,ReleaseDirectory.parse program = some (a.directory,cost) ∧ cost ≤ ticks ∧
      a.remaining = ticks-cost ∧ (a.directory.starts.2.zip a.directory.routines).mapM (definition scratch a.directory) = some a.summaries := by
  simp only [ReleaseDirectory.checkedRows,bind,Option.bind_eq_some_iff] at admitted
  obtain ⟨⟨d,c⟩,parsed,_,ok,defs,checked,eq⟩ := admitted
  cases eq
  by_cases enough : c ≤ ticks
  · exact ⟨c,parsed,enough,rfl,checked⟩
  · simp [guard,failure,enough] at ok

private theorem bytes_of_def {d : ReleaseControl.Directory} {wire : Nat × Bytes} {v : ReleaseReplay.Definition d}
    (parsed : ReleaseReplay.definition d wire = some v) : v.bytes = wire.2 := by
  unfold ReleaseReplay.definition at parsed
  split at parsed <;> cases parsed
  rfl

private theorem definition_bytes {d : ReleaseControl.Directory} {bs : List (Nat × Bytes)} {defs : List (ReleaseReplay.Definition d)}
    (checked : bs.mapM (ReleaseReplay.definition d) = some defs) : defs.map (·.bytes) = bs.map Prod.snd := by
  induction bs generalizing defs with
  | nil => cases checked; rfl
  | cons b bs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at checked
    obtain ⟨x,h,rest,hr,eq⟩ := checked
    cases eq
    simp [bytes_of_def h,ih hr]

theorem admission_defs {scratch : Driver.Scratch} {program : Bytes} {ticks : Nat}
    {a : ReleaseDirectory.Scanned Def} (admitted : ReleaseDirectory.checkedRows (definition scratch) ticks program = some a)
    (size : program.length ≤ 4000000) :
    ∃ defs : List (ReleaseReplay.Definition a.directory),a.summaries = defs.map Def.ofChecked ∧
      ∀ defn ∈ defs,defn.bytes.length ≤ 4000000 := by
  obtain ⟨cost,parsed,_,_,checked⟩ := admission_of_native admitted
  rw [definitions_eq scratch _ _ (body_bound parsed size)] at checked
  obtain ⟨defs,h,mapped⟩ := Option.map_eq_some_iff.mp checked
  refine ⟨defs,mapped.symm,fun defn mem => ?_⟩
  have inside : defn.bytes ∈ defs.map (·.bytes) := List.mem_map_of_mem mem
  rw [definition_bytes h] at inside
  obtain ⟨pair,member,eq⟩ := List.mem_map.mp inside
  rw [← eq]
  exact body_bound parsed size pair member

end RegScript.CSource.DeclaredBody
