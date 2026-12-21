import RegScript.CSource.Value.Cache

namespace RegScript.CSource.Sighash

/-- A cache hit keeps all flags. Changing sites invalidates the mask,
leaving the bytes of all seven slots untouched. -/
def Cache.atSite (c : Cache) (site : UInt32) : Cache :=
  if site = c.site then c else {c with site,mask := 0}

private theorem sameCache {a b : Cache} (h : a.view = b.view) : a = b := by
  cases a; cases b
  simp only [Cache.view,Native.DigestCache.mk.injEq,Cache.mk.injEq] at *
  exact ⟨h.1,h.2.1,funext fun i => Subtype.ext (congrFun h.2.2 i)⟩

/-- Lift the imported store proof from the digest view to the full cache. -/
theorem select_eq (c : Cache) (site : UInt32) : select c site = c.atSite site := by
  apply sameCache
  rw [select_view]
  by_cases same : site = c.site <;> simp [Cache.atSite,Native.DigestCache.select,Cache.view,same]

end RegScript.CSource.Sighash
