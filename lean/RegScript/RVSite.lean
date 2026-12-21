import RegScript.RV64
import RegScript.RVLeaves
import RegScript.CSource.Value.Cache

namespace RegScript.RVSite
open RV64
open CSource.Sighash (Cache select select_view)

private def update (m : Alu) (p site : Nat) : Trace :=
  .read 4 (m.plus p 76) fun prev =>
    if m.signed 32 prev = site then .ret p else
    .write 4 (m.plus p 76) (m.low site)
      (.write 1 (m.plus p 80) (m.byte 0) (.ret p))

private theorem execute (m : Alu) (r : Registers) :
    run m (load rsSelectSiteBytes 0) 5 0 r = update m (r 10) (r 11) := by rfl

/-- A cache hit reads only the previous site. On a miss the only writes
are the new site and the cleared mask. The digest bytes are untouched.
The C result is void and a0 still holds the machine address. -/
theorem call_select (r : Registers) (c : Cache) (site : UInt32) {p : Nat}
    (room : p + 81 ≤ 2^64) :
    let next := select c site
    next.view = c.view.select site ∧
    (call rsSelectSiteBytes 5 p (sx 32 site.toNat) r).matches
      (.read 4 (p+76) c.site.toNat :: if c.site = site then [] else
        [.write 4 (p+76) next.site.toNat, .write 1 (p+80) next.mask.toNat]) p := by
  refine ⟨select_view c site, ?_⟩
  rw [call, execute]
  change (update rv p (sx 32 site.toNat)).matches _ _
  have old := c.site.toNat_lt
  have new := site.toNat_lt
  have same : sx 32 c.site.toNat = sx 32 site.toNat ↔ c.site = site := by
    rw [← UInt32.toNat_inj]
    unfold sx
    split <;> split <;> omega
  have low : sx 32 site.toNat % 2^32 = site.toNat := by unfold sx; split <;> omega
  simp only [update, rv, Trace.matches, Trace.reaches, same, select, CSource.Sighash.site_writes,
    RestrictedC.selectSiteProgram,
    RestrictedC.runSite, bne_iff_ne]
  by_cases h : c.site = site <;> simp [h, Trace.reaches, low, add] <;> omega

end RegScript.RVSite
