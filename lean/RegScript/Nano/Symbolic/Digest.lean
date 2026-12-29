import RegScript.ReleaseOrdinary

namespace RegScript.NanoBase.Symbolic.Digest
open VM CSource.Sighash Native

def provider (ctx : Context) : HostDigest := fun site flag => do
  let bytes ← ctx.sighash site.toNat flag
  if fits : bytes.length = 32 then some ⟨bytes, fits⟩ else none

def read (ctx : Context) (site : UInt32) (flag : UInt8) : Option Bytes := do
  guard ((CCrypto.sighashSlot flag).toNat < 7)
  let bytes ← ctx.sighash site.toNat flag
  guard (bytes.length = 32)
  return bytes

/-- A malformed callback result fails on both sides before cache insertion. -/
theorem view (ctx : Context) (c : Cache) (flag : UInt8) :
    (cached (provider ctx) c flag).map (fun p => (p.1.val,p.2.view)) =
      c.view.fetch ctx flag := by
  unfold cached DigestCache.fetch
  by_cases ok : (CCrypto.sighashSlot flag).toNat < 7
  · simp only [dif_pos ok]
    by_cases hit : (c.mask &&& (1 <<< CCrypto.sighashSlot flag) != 0) = true
    · simp only [if_pos hit]
      split
      · rfl
      · rename_i miss; exact False.elim (miss hit)
    · simp only [if_neg hit, provider, bind]
      split
      · rename_i live; exact False.elim (hit live)
      cases ctx.sighash c.site.toNat flag with
      | none => rfl
      | some bs =>
        simp only [Option.bind_some, guard]
        split
        · simp only [pure, Option.bind_some, Option.map_some, Cache.view]
          congr 3
          funext i
          split <;> rfl
        · rfl
  · simp only [dif_neg ok]; rfl

theorem fetch (ctx : Context) (c : Cache) (site : UInt32) (flag : UInt8)
    (ok : c.view.Agrees ctx) :
    Option.Rel (fun bs p => bs = p.1.val ∧ p.2.view.Agrees ctx)
      (read ctx site flag) (cached (provider ctx) (c.atSite site) flag) := by
  have agree : (c.atSite site).view.Agrees ctx := by
    rw [← select_eq, select_view]
    exact DigestCache.select_agrees ok site
  have eq := DigestCache.fetch_eq agree flag
  have pos : (c.atSite site).site = site := by unfold Cache.atSite; split <;> simp_all
  change _ = read ctx (c.atSite site).site flag at eq
  rw [pos] at eq
  rw [← eq]
  have result := view ctx (c.atSite site) flag
  cases e : cached (provider ctx) (c.atSite site) flag with
  | none => rw [e] at result; rw [← result]; exact .none
  | some p =>
    rw [e] at result
    rw [← result]
    exact .some ⟨rfl, DigestCache.fetch_agrees agree result.symm⟩

end RegScript.NanoBase.Symbolic.Digest
