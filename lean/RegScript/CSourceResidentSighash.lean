import RegScript.CSourceDest
import RegScript.CSourceSighash

namespace RegScript.CSource.ResidentSighash
open VM CellWrite

/-- The selected digest and the resident workspace are disjoint C objects.
Block zero borrows the digest. Existing workspace addresses move up by one
for the duration of the write, preserving every offset and alias. -/
private def shift (p : Pointer) : Pointer := {p with block := p.block + 1}

private def joinedLayout (l : Layout) : Layout :=
  {l with payload := shift l.payload, overflow := fun j => shift (l.overflow j)}

private def withDigest (q : Dest.State σ) (bs : Bytes) : Dest.State σ :=
  {q with memory := {q.memory with
    capacity := fun | 0 => bs.length | b+1 => q.memory.capacity b
    byte := fun p => match p.block with
      | 0 => bs[p.offset]?.getD 0
      | b+1 => q.memory.byte ⟨b, p.offset⟩}}

private def workspace (q : Dest.State σ) : Dest.State σ :=
  {q with memory := {q.memory with
    capacity := fun b => q.memory.capacity (b+1)
    byte := fun p => q.memory.byte (shift p)}}

private def digestSpan (bs : Bytes) : CellWrite.Span :=
  ⟨some ⟨0, 0⟩, bs.length⟩

private theorem address (l : Layout) (j : Nat) :
    (joinedLayout l).ptr j = shift (l.ptr j) := by
  by_cases h : l.resident j
  · have h' : (joinedLayout l).resident j := h
    simp only [Layout.ptr, if_pos h, if_pos h']
    rfl
  · have h' : ¬(joinedLayout l).resident j := h
    simp only [Layout.ptr, if_neg h, if_neg h']
    rfl

private theorem split_join (q : Dest.State σ) (bs : Bytes) :
    workspace (withDigest q bs) = q := rfl

private theorem digest_bytes (q : Dest.State σ) (bs : Bytes) :
    (digestSpan bs).bytes (withDigest q bs).memory = bs := by
  apply List.ext_getElem
  · simp [CellWrite.Span.bytes, digestSpan, readBytes]
  · intro i hi hj
    simp [CellWrite.Span.bytes, digestSpan, readBytes, withDigest, Pointer.add, hj]

private theorem observe_eq (d : Decoder σ) (l : Layout) (q : Dest.State σ) :
    Dest.observe d (joinedLayout l) q = Dest.observe d l (workspace q) := by
  have slot (i : Nat) :
      slotValue d (joinedLayout l) q.memory i =
        slotValue d l (workspace q).memory i := by
    simp only [slotValue, address]
    rfl
  simp [Dest.observe, slot, workspace]

private theorem resident {l : Layout} {q : Dest.State σ}
    (h : Dest.Resident l q.memory) (bs : Bytes) :
    Dest.Resident (joinedLayout l) (withDigest q bs).memory := by
  refine ⟨h.width, h.slots, ?_⟩
  intro i hi
  rw [address]
  exact h.backing i hi

/-- rs_write_value with the borrowed digest span, returning the real workspace
on success. No storage provider contract is needed for a resident call. -/
def write (p : Providers σ) (l : Layout) (q : Dest.State σ) (dst : Nat)
    (bs : Bytes) : Option (Dest.State σ) := do
  let (ok, next) ← Dest.call p (joinedLayout l) (withDigest q bs) dst (digestSpan bs)
  if ok then some (workspace next) else none

theorem write_eq (p : Providers σ) (d : Decoder σ) (l : Layout)
    (q : Dest.State σ) (free : List Nat) (owns : (Dest.observe d l q).Valid free)
    (live : Dest.Resident l q.memory) (vm : Machine) (dst : Nat) (bs : Bytes) :
    (write p l q dst bs).map (fun n => (Dest.observe d l n).view vm) =
      ((Dest.observe d l q).view vm).write dst bs := by
  have valid : (digestSpan bs).valid (withDigest q bs).memory := by
    simp [digestSpan, CellWrite.Span.valid, withDigest]
  have eq := Dest.write_eq p d (joinedLayout l) (withDigest q bs) vm dst
    (digestSpan bs) free (by simpa [observe_eq, split_join] using owns)
    (resident live bs) valid
  rw [observe_eq, split_join, digest_bytes] at eq
  rw [← eq]
  unfold write
  cases Dest.call p (joinedLayout l) (withDigest q bs) dst (digestSpan bs) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ok, next⟩
    cases ok <;> simp [observe_eq]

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
