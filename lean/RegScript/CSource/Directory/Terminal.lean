import RegScript.CSource.Directory.Preflight

namespace RegScript.ReleaseDirectory

theorem admitted_ready {scan : Bytes → Option α} {marker : Bytes → Bool} {ticks : Nat}
    {program : Bytes} {a : Scanned α} (h : preflight scan marker ticks program = some (.ready a)) :
    nativeAdmit scan ticks program = some a := by
  rw [← complete_eq scan marker,h];rfl

private theorem marker_remaining {scan : Bytes → Option α} {marker : Bytes → Bool} {xs : List Bytes}
    {d dir : Directory} {n left : Nat}
    (h : scanRows scan marker d n xs = some (.marker dir left)) : left=n := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [scanRows] at h
    split at h
    · split at h <;> cases h;rfl
    · obtain ⟨b,found,eq⟩ := Option.map_eq_some_iff.mp h
      cases b with
      | marker => cases eq; exact ih found
      | ready => cases eq

theorem admitted_marker {scan : Bytes → Option α} {marker : Bytes → Bool} {ticks : Nat}
    {program : Bytes} {dir : Directory} {left : Nat}
    (h : preflight scan marker ticks program = some (.marker dir left)) : left ≤ ticks := by
  rw [preflight_eq] at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨d,cost⟩,_,_,_,found⟩ := h
  rw [marker_remaining found]
  exact Nat.sub_le ..

end RegScript.ReleaseDirectory
