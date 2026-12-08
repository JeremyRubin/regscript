import RegScript.CCrypto

namespace RegScript.Native
open VM

/-- The physical flag mask and seven digest slots in the handwritten VM. -/
structure DigestCache where
  site : UInt32
  mask : UInt8
  slots : Fin 7 → Bytes

namespace DigestCache

private abbrev slot := CCrypto.sighashSlot

private def present (mask i : UInt8) := mask &&& (1 <<< i) != 0

/-- Each live slot names the digest of its flag at the currently selected
site. The bytes of an invalidated slot may have any value. -/
def Agrees (c : DigestCache) (ctx : Context) : Prop :=
  ∀ flag (h : (slot flag).toNat < 7), present c.mask (slot flag) →
    let bytes := c.slots ⟨_, h⟩
    ctx.sighash c.site.toNat flag = some bytes ∧ bytes.length = 32

theorem empty_agrees (site : UInt32) (slots : Fin 7 → Bytes) (ctx : Context) :
    Agrees ⟨site, 0, slots⟩ ctx := by simp [Agrees, present]

def select (c : DigestCache) (site : UInt32) : DigestCache :=
  if site = c.site then c else {c with site, mask := 0}

theorem select_agrees {c : DigestCache} {ctx : Context} (h : Agrees c ctx) (site : UInt32) :
    Agrees (c.select site) ctx := by
  unfold select
  split
  · exact h
  · exact empty_agrees _ _ _

private theorem present_insert (mask s t : UInt8) (hs : s.toNat < 7) (ht : t.toNat < 7) :
    present (mask ||| (1 <<< s)) t = (s == t || present mask t) := by
  change s < 7 at hs
  change t < 7 at ht
  simp only [present, bne]
  bv_decide

private theorem slot_inj {a b : UInt8} (valid : (slot a).toNat < 7) (same : slot a = slot b) :
    a = b := by
  change slot a < 7 at valid
  simp only [slot, CCrypto.sighashSlot] at *
  bv_decide

private def insert (c : DigestCache) (i : UInt8) (bytes : Bytes) : DigestCache :=
  {c with mask := c.mask ||| (1 <<< i), slots := fun j => if j.val = i.toNat then bytes else c.slots j}

private theorem insert_agrees {c : DigestCache} {ctx : Context} (ok : c.Agrees ctx)
    {flag : UInt8} (valid : (slot flag).toNat < 7) {bytes : Bytes}
    (digest : ctx.sighash c.site.toNat flag = some bytes) (len : bytes.length = 32) :
    Agrees (c.insert (slot flag) bytes) ctx := by
  intro other h live
  change present (c.mask ||| (1 <<< slot flag)) (slot other) = true at live
  rw [present_insert _ _ _ valid h] at live
  by_cases same : slot flag = slot other
  · obtain rfl := slot_inj valid same
    simpa [insert] using And.intro digest len
  · have dist : (slot other).toNat ≠ (slot flag).toNat := fun eq => same (UInt8.toNat_inj.mp eq.symm)
    have hit : present c.mask (slot other) := by simpa [same] using live
    simpa [insert, dist] using ok other h hit

/-- A successful miss installs the host result. Repeated reads of a live
slot return its bytes with the cache unchanged. -/
def fetch (c : DigestCache) (ctx : Context) (flag : UInt8) : Option (Bytes × DigestCache) := do
  let i := slot flag
  if h : i.toNat < 7 then
    if present c.mask i then return (c.slots ⟨_, h⟩, c)
    let bytes ← ctx.sighash c.site.toNat flag
    guard (bytes.length = 32)
    return (bytes, c.insert i bytes)
  else none

/-- The only precondition for cache hits is inductive over lookup and site
selection. The projected result includes invalid flags and host failure. -/
theorem fetch_eq {c : DigestCache} {ctx : Context} (ok : c.Agrees ctx) (flag : UInt8) :
    (c.fetch ctx flag).map Prod.fst = (do
      guard ((slot flag).toNat < 7)
      let bytes ← ctx.sighash c.site.toNat flag
      guard (bytes.length = 32)
      return bytes) := by
  by_cases h : (slot flag).toNat < 7
  · by_cases live : present c.mask (slot flag)
    · obtain ⟨val, size⟩ := ok _ h live
      simp [fetch, h, live, guard, val, size]
    · cases val : ctx.sighash c.site.toNat flag with
      | none => simp [fetch, h, live, val, guard]
      | some bytes => by_cases size : bytes.length = 32 <;> simp [fetch, h, live, val, guard, size, failure]
  · simp [fetch, h, guard, failure]

theorem fetch_agrees {c : DigestCache} {ctx : Context} (ok : c.Agrees ctx)
    {flag : UInt8} {bytes : Bytes} {next : DigestCache} (got : c.fetch ctx flag = some (bytes, next)) :
    next.Agrees ctx := by
  simp only [fetch] at got
  split at got
  · rename_i h
    split at got
    · cases got
      exact ok
    · cases val : ctx.sighash c.site.toNat flag with
      | none => simp [val] at got
      | some data =>
        by_cases size : data.length = 32
        · simp [val, guard, size] at got
          exact got.2 ▸ insert_agrees ok h val size
        · simp [val, guard, size, failure] at got
  · contradiction

/-- Filling or reading a digest slot preserves the signing site. -/
theorem fetch_site {c : DigestCache} {ctx : Context} {flag : UInt8} {bytes : Bytes}
    {next : DigestCache} (got : c.fetch ctx flag = some (bytes, next)) : next.site = c.site := by
  simp only [fetch] at got
  split at got
  · split at got
    · cases got; rfl
    · cases host : ctx.sighash c.site.toNat flag with
      | none => simp [host] at got
      | some v =>
        by_cases width : v.length = 32 <;> simp [host, width, guard, failure] at got
        exact got.2 ▸ rfl
  · contradiction

/-- Run the SIGHASH opcode body with its native cache. The dispatcher has
already charged for the instruction. -/
def sighash (c : DigestCache) (ctx : Context) (st : Machine) (header flag : UInt8) :
    Option (Machine × DigestCache) := do
  let paid ← st.debit 25
  let (bytes, next) ← c.fetch ctx flag
  let written ← paid.write (header.toNat % 16) bytes
  return (written, next)

theorem sighash_eq {c : DigestCache} {ctx : Context} (ok : c.Agrees ctx)
    (st : Machine) (site : st.site = c.site.toNat) (iteration : Option Nat) (header flag : UInt8)
    (family : header.toNat / 16 = 13) :
    (c.sighash ctx st header flag).map Prod.fst = base ctx iteration header [flag] st := by
  rw [CCrypto.sighash_correct ctx iteration header flag st family]
  have fetched := c.fetch_eq ok flag
  by_cases valid : (slot flag).toNat < 7
  · have valid' : slot flag < 7 := valid
    simp only [valid, guard, if_true, pure, bind, Option.bind_some] at fetched
    simp only [valid', guard, if_true, pure, bind, Option.bind_some]
    cases charge : st.debit 25 with
    | none => simp [sighash, charge]
    | some paid =>
      have same : paid.site = c.site.toNat := by
        unfold Machine.debit at charge
        split at charge <;> cases charge
        exact site
      simp only [Option.bind_some, same]
      cases host : ctx.sighash c.site.toNat flag with
      | none =>
        rw [host] at fetched
        cases got : c.fetch ctx flag <;> simp_all [sighash]
      | some bytes =>
        rw [host] at fetched
        by_cases size : bytes.length = 32 <;> cases got : c.fetch ctx flag <;>
          simp_all [sighash, failure]
        cases paid.write (header.toNat % 16) bytes <;> rfl
  · have invalid : ¬ slot flag < 7 := valid
    have miss : c.fetch ctx flag = none := by simp [fetch, valid]
    cases charge : st.debit 25 <;> simp [sighash, charge, miss, invalid, guard, failure]

theorem sighash_agrees {c : DigestCache} {ctx : Context} (ok : c.Agrees ctx)
    {st written : Machine} {header flag : UInt8} {next : DigestCache}
    (ran : c.sighash ctx st header flag = some (written, next)) : next.Agrees ctx := by
  cases paid : st.debit 25 with
  | none => simp [sighash, paid] at ran
  | some machine =>
    cases got : c.fetch ctx flag with
    | none => simp [sighash, paid, got] at ran
    | some pair =>
      rcases pair with ⟨bytes, updated⟩
      cases write : machine.write (header.toNat % 16) bytes <;> simp [sighash, paid, got, write] at ran
      exact ran.2 ▸ fetch_agrees ok got

end DigestCache
end RegScript.Native
