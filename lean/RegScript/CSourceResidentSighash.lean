import RegScript.CSourceBorrowedWrite
import RegScript.CSource.Value.Cache

namespace RegScript.CSource.ResidentSighash
open VM CellWrite BorrowedWrite

/-- Source execution of the cached SIGHASH handler, including the
destination router, stack allocation and the resident byte transfer. -/
def call (p : Providers σ) (l : Layout) (q : Dest.State σ)
    (host : Sighash.HostDigest) (header : UInt8) (program : Bytes)
    (r : Reader) (w : Charge.Work) (c : Sighash.Cache) :=
  Sighash.call (write p l q) host (header.toNat % 16) program r w c

def machine (d : Decoder σ) (l : Layout) (q : Dest.State σ)
    (vm : Machine) (remaining : Nat) (site : UInt32) :=
  (Dest.observe d l q).view {vm with work := remaining, site := site.toNat}

/-- On an owned, fully resident workspace the source handler returns the
cached native result, advances the same program cursor and accounts for the
25 work units. Both failed handlers discard their transient workspace. -/
theorem call_eq (p : Providers σ) (d : Decoder σ) (l : Layout)
    (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (live : Dest.Resident l q.memory) (host : Sighash.HostDigest)
    (ctx : Context) (faithful : ∀ site f,
      (host site f).map Subtype.val = ctx.sighash site.toNat f)
    (vm : Machine) (header : UInt8) (program : Bytes) (r : Reader)
    (w : Charge.Work) (c : Sighash.Cache) {sizeMax : Nat}
    (backed : r.Live program sizeMax)
    (budget : w.spent.toNat + w.remaining.toNat < 2^32) :
    (call p l q host header program r w c).map
        (fun (rest, paid, cache, after) =>
          (rest.unread program, paid.spent.toNat,
           machine d l after vm paid.remaining.toNat cache.site, cache.view)) =
      (do
        let flag :: tail := r.unread program | none
        let (result, next) ← c.view.sighash ctx
          (machine d l q vm w.remaining.toNat c.site) header flag
        return (tail, w.spent.toNat + 25, result, next)) := by
  have eq := congrArg
    (Option.map (fun (rest, spent, remaining, cache, state) =>
      (rest, spent, machine d l state vm remaining cache.site, cache)))
    (Sighash.call_eq (write p l q) host ctx faithful (header.toNat % 16)
      program r w c backed budget)
  rw [Option.map_map] at eq
  refine eq.trans ?_
  cases r.unread program with
  | nil => rfl
  | cons flag tail =>
    by_cases funded : 25 ≤ w.remaining.toNat
    · simp only [Native.DigestCache.sighash, Machine.debit, machine,
        Native.Store.view, funded, guard, if_true, pure, bind, Option.bind_some]
      cases fh : c.view.fetch ctx flag with
      | none => rfl
      | some pair =>
        rcases pair with ⟨bytes, next⟩
        have site := Native.DigestCache.fetch_site fh
        simp only [Option.bind_some]
        have stored := write_eq p d l q free owns live
          {vm with work := w.remaining.toNat - 25, site := c.site.toNat}
          (header.toNat % 16) bytes
        simp only [Native.Store.view] at stored
        rw [← stored]
        cases actual : write p l q (header.toNat % 16) bytes <;> simp [site]
    · simp [Native.DigestCache.sighash, Machine.debit, machine,
        Native.Store.view, funded, guard, failure]

/-- For SIGHASH headers and a cache whose live entries are the host's
digests, the resident C instruction has exactly the VM opcode result. -/
theorem base_eq (p : Providers σ) (d : Decoder σ) (l : Layout)
    (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (live : Dest.Resident l q.memory) (host : Sighash.HostDigest)
    (ctx : Context) (faithful : ∀ site f,
      (host site f).map Subtype.val = ctx.sighash site.toNat f)
    (vm : Machine) (iteration : Option Nat) (header : UInt8)
    (family : header.toNat / 16 = 13) (program : Bytes) (r : Reader)
    (w : Charge.Work) (c : Sighash.Cache) (agrees : c.view.Agrees ctx)
    {sizeMax : Nat} (backed : r.Live program sizeMax)
    (budget : w.spent.toNat + w.remaining.toNat < 2^32) :
    (call p l q host header program r w c).map
        (fun (_, paid, cache, after) =>
          machine d l after vm paid.remaining.toNat cache.site) =
      (do
        let flag :: _ := r.unread program | none
        base ctx iteration header [flag]
          (machine d l q vm w.remaining.toNat c.site)) := by
  have eq := congrArg (Option.map (fun (_, _, result, _) => result))
    (call_eq p d l q free owns live host ctx faithful vm header
      program r w c backed budget)
  rw [Option.map_map] at eq
  refine eq.trans ?_
  cases r.unread program with
  | nil => rfl
  | cons flag tail =>
    let st := machine d l q vm w.remaining.toNat c.site
    have native := Native.DigestCache.sighash_eq agrees st rfl iteration header flag family
    refine Eq.trans ?_ native
    dsimp only [st]
    cases c.view.sighash ctx (machine d l q vm w.remaining.toNat c.site) header flag <;> rfl

end RegScript.CSource.ResidentSighash
