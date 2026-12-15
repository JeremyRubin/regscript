import RegScript.CSourceDeclaredBody

namespace RegScript.CSource.DeclaredBody

/-- A successful native admission exposes only backed slices from the
original directory and the two declaration debits. -/
theorem admission_of_native {scratch : Driver.Scratch} {program : Bytes} {ticks : Nat}
    {a : ReleaseDirectory.Scanned Def}
    (admitted : ReleaseDirectory.nativeAdmit (definition scratch) ticks program = some a) :
    ∃ cost,ReleaseDirectory.parse program = some (a.directory,cost) ∧ cost ≤ ticks ∧
      a.remaining = ticks-cost ∧ a.directory.routines.mapM (definition scratch) = some a.summaries := by
  rw [ReleaseDirectory.native_admit_eq] at admitted
  simp only [ReleaseDirectory.admit,bind,Option.bind_eq_some_iff] at admitted
  obtain ⟨⟨d,c⟩,parsed,_,ok,defs,checked,eq⟩ := admitted
  cases eq
  by_cases enough : c ≤ ticks
  · exact ⟨c,parsed,enough,rfl,checked⟩
  · simp [guard,failure,enough] at ok

private theorem bytes_of_def {wire : Bytes} {v : ReleaseReplay.Definition}
    (parsed : ReleaseReplay.definition wire = some v) : v.bytes = wire := by
  unfold ReleaseReplay.definition at parsed
  split at parsed <;> cases parsed
  rfl

private theorem definition_bytes {bs : List Bytes} {defs : List ReleaseReplay.Definition}
    (checked : bs.mapM ReleaseReplay.definition = some defs) : defs.map (·.bytes) = bs := by
  induction bs generalizing defs with
  | nil => cases checked; rfl
  | cons b bs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at checked
    obtain ⟨x,h,rest,hr,eq⟩ := checked
    cases eq
    simp [bytes_of_def h,ih hr]

theorem admission_defs {scratch : Driver.Scratch} {program : Bytes} {ticks : Nat}
    {a : ReleaseDirectory.Scanned Def} (admitted : ReleaseDirectory.nativeAdmit (definition scratch) ticks program = some a)
    (size : program.length ≤ 4000000) :
    ∃ defs : List ReleaseReplay.Definition,a.summaries = defs.map Def.ofChecked ∧
      ∀ defn ∈ defs,defn.bytes.length ≤ 4000000 := by
  obtain ⟨cost,parsed,_,_,checked⟩ := admission_of_native admitted
  have bounds : ∀ b ∈ a.directory.routines,b.length ≤ 4000000 :=
    fun b mem => Nat.le_trans (ReleaseDirectory.slice_size parsed b (by simp [mem])) size
  rw [definitions_eq scratch _ bounds] at checked
  obtain ⟨defs,h,mapped⟩ := Option.map_eq_some_iff.mp checked
  refine ⟨defs,mapped.symm,fun defn mem => bounds defn.bytes ?_⟩
  rw [←definition_bytes h]
  exact List.mem_map_of_mem mem

end RegScript.CSource.DeclaredBody
