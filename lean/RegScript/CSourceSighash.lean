import RegScript.CSourceCharge
import RegScript.CSourceReaderCore
import RegScript.NativeCache

namespace RegScript.CSource.Sighash
open Native VM

private structure Body where
  cost : Nat
  smallLast : Nat
  largeFirst : Nat
  largeLast : Nat
  bias : Nat
  width : Nat

private def Body.lines (b : Body) : List String := [
  "static _Bool sighash(Machine *m, Reader *r, unsigned int dst) {", "    uint8_t flag;",
  s!"    if (!rs_byte(r, &flag) || !debit(m, {b.cost}))", "        return 0;",
  "    unsigned int index;", s!"    if (flag <= {b.smallLast})", "        index = flag;",
  s!"    else if (flag >= {b.largeFirst} && flag <= {b.largeLast})",
  s!"        index = flag - {b.largeFirst}U + {b.bias};", "    else", "        return 0;",
  "    if (!(m->cached_flags & (1U << index))) {",
  "        if (!m->v->sighash || !m->v->sighash(m->v->user, flag, m->site, m->digests[index]))",
  "            return 0;", "        m->cached_flags |= (uint8_t)(1U << index);", "    }",
  "    return rs_write_value(m, dst, (RsSpan){m->digests[index], " ++ toString b.width ++ "});", "}"]

private def imported : { b : Body // cHandlerLines! "values.c" "sighash" = b.lines } :=
  ⟨⟨25, 3, 129, 131, 4, 32⟩, by decide +kernel⟩

private structure Select where
  clear : UInt8
  changed : Bool

private def Select.render (s : Select) : String :=
  "void rs_select_site(Machine *m, uint32_t position) {\n    if (m->site " ++
    (if s.changed then "!=" else "==") ++ " position) {\n        m->site = position;\n" ++
    "        m->cached_flags = " ++ toString s.clear.toNat ++ ";\n    }\n}"

private def selectBody : { s : Select // cMemoryFunction! "rs_select_site" = s.render } :=
  ⟨⟨0, true⟩, by decide +kernel⟩

abbrev Digest := { bytes : Bytes // bytes.length = 32 }

/-- The provider's successful call fills the 32 bytes of its output slot. -/
abbrev HostDigest := UInt32 → UInt8 → Option Digest

structure Cache where
  site : UInt32
  mask : UInt8
  slots : Fin 7 → Digest

abbrev Cache.view (c : Cache) : DigestCache := ⟨c.site, c.mask, fun i => (c.slots i).val⟩

def select (c : Cache) (site : UInt32) : Cache :=
  if (c.site != site) == selectBody.val.changed then {c with site, mask := selectBody.val.clear} else c

theorem select_view (c : Cache) (site : UInt32) : (select c site).view = c.view.select site := by
  by_cases eq : c.site = site <;> simp [select, selectBody, Cache.view, DigestCache.select, eq, Ne.symm]

private def index (flag : UInt8) : Nat :=
  let f := flag.toUInt32
  let b := imported.val
  if f.toNat ≤ b.smallLast then f.toNat
  else if b.largeFirst ≤ f.toNat ∧ f.toNat ≤ b.largeLast then (f - b.largeFirst.toUInt32 + b.bias.toUInt32).toNat
  else 7

private theorem index_eq (flag : UInt8) : index flag = (CCrypto.sighashSlot flag).toNat := by
  have table : ∀ i : Fin 256, index i.val.toUInt8 = (CCrypto.sighashSlot i.val.toUInt8).toNat := by
    decide +kernel
  simpa using table ⟨flag.toNat, flag.toNat_lt⟩

private def bit (i : Nat) : UInt32 := 1 <<< i.toUInt32

private theorem masks (m : UInt8) (i : Fin 7) :
    (m.toUInt32 &&& bit i.val != 0) = (m &&& (1 <<< i.val.toUInt8) != 0) ∧
    m ||| (bit i.val).toUInt8 = m ||| (1 <<< i.val.toUInt8) := by
  have table : ∀ a : Fin 256, ∀ j : Fin 7,
      (a.val.toUInt8.toUInt32 &&& bit j.val != 0) = (a.val.toUInt8 &&& (1 <<< j.val.toUInt8) != 0) ∧
      a.val.toUInt8 ||| (bit j.val).toUInt8 = a.val.toUInt8 ||| (1 <<< j.val.toUInt8) := by decide +kernel
  simpa using table ⟨m.toNat, m.toNat_lt⟩ i

private def lookupAt (i : Nat) (host : HostDigest) (c : Cache)
    (flag : UInt8) : Option (Digest × Cache) := do
  if hi : i < 7 then
    if c.mask.toUInt32 &&& bit i != 0 then return (c.slots ⟨i, hi⟩, c)
    let bytes ← host c.site flag
    let next := {c with mask := c.mask ||| (bit i).toUInt8,
                        slots := fun j => if j.val = i then bytes else c.slots j}
    return (bytes, next)
  else none

/-- Cache state and the borrowed result for the destination write. The caller
discards the state of a failed opcode. A cache hit never calls the provider. -/
def lookup (host : HostDigest) (c : Cache) (flag : UInt8) :=
  lookupAt (index flag) host c flag

/-- Logical seven-slot cache. A valid flag maps to a single UInt8 bit;
a hit bypasses the callback and a miss installs its entire typed digest. -/
def cached (provider : HostDigest) (c : Cache) (flag : UInt8) : Option (Digest × Cache) := do
  let id := CCrypto.sighashSlot flag
  if h : id.toNat < 7 then
    if c.mask &&& (1 <<< id) != 0 then return (c.slots ⟨_,h⟩, c)
    let digest ← provider c.site flag
    let next := {c with
      mask := c.mask ||| (1 <<< id)
      slots := fun i => if i.val = id.toNat then digest else c.slots i}
    return (digest, next)
  else none

theorem lookup_eq (provider : HostDigest) (c : Cache) (flag : UInt8) :
    lookup provider c flag = cached provider c flag := by
  unfold lookup
  rw [index_eq]
  by_cases ok : (CCrypto.sighashSlot flag).toNat < 7
  · obtain ⟨hit, update⟩ := masks c.mask ⟨_, ok⟩
    simp only [Nat.toUInt8, UInt8.ofNat_toNat] at hit update
    simp only [cached, lookupAt, dif_pos ok, hit, update]
  · simp only [cached, lookupAt, dif_neg ok]

private def fetchAt (i : UInt8) (c : DigestCache) (ctx : Context)
    (flag : UInt8) : Option (Bytes × DigestCache) := do
  if h : i.toNat < 7 then
    if c.mask &&& (1 <<< i) != 0 then return (c.slots ⟨_, h⟩, c)
    let bytes ← ctx.sighash c.site.toNat flag
    guard (bytes.length = 32)
    return (bytes, {c with
      mask := c.mask ||| (1 <<< i)
      slots := fun j => if j.val = i.toNat then bytes else c.slots j})
  else none

private theorem lookupAt_view (i : UInt8) (host : HostDigest) (ctx : Context)
    (faithful : ∀ site f, (host site f).map Subtype.val = ctx.sighash site.toNat f)
    (c : Cache) (flag : UInt8) :
    (lookupAt i.toNat host c flag).map (fun (d, n) => (d.val, n.view)) =
      fetchAt i c.view ctx flag := by
  unfold lookupAt fetchAt
  by_cases hi : i.toNat < 7
  · obtain ⟨bits, update⟩ := masks c.mask ⟨_, hi⟩
    simp only [Nat.toUInt8, UInt8.ofNat_toNat] at bits update
    simp only [dif_pos hi, Cache.view, bits, update]
    by_cases hit : (c.mask &&& (1 <<< i) != 0) = true
    · simp only [if_pos hit]; rfl
    · simp only [if_neg hit, ← faithful c.site flag]
      cases called : host c.site flag with
      | none => rfl
      | some d =>
        simp [guard, d.property]
        funext j
        split <;> rfl
  · simp [hi]

theorem lookup_view (host : HostDigest) (ctx : Context)
    (faithful : ∀ site f, (host site f).map Subtype.val = ctx.sighash site.toNat f)
    (c : Cache) (flag : UInt8) :
    (lookup host c flag).map (fun (d, n) => (d.val, n.view)) = c.view.fetch ctx flag := by
  unfold lookup
  rw [index_eq]
  exact lookupAt_view _ host ctx faithful c flag

/-- A successful call reports the advanced program reader, both work
counters, the resident cache, and the result of the destination write.
Failure discards the scratch machine as in the verifier. -/
def call (write : Nat → Bytes → Option α) (host : HostDigest)
    (dst : Nat) (memory : Bytes) (r : Reader) (w : Charge.Work)
    (c : Cache) : Option (Reader × Charge.Work × Cache × α) := do
  let (flag, rest) ← Reader.byte? memory r
  let (ok, paid) ← Charge.debit imported.val.cost w
  guard ok
  let (digest, next) ← lookup host c flag
  let result ← write dst (digest.val.take imported.val.width)
  return (rest, paid, next, result)

/-- The reader and debit are the imported C functions. The two boundary
calls are the embedding's digest provider and the destination write. -/
theorem call_eq (write : Nat → Bytes → Option α) (host : HostDigest)
    (ctx : Context)
    (faithful : ∀ site f,
      (host site f).map Subtype.val = ctx.sighash site.toNat f)
    (dst : Nat) (memory : Bytes) (r : Reader) (w : Charge.Work)
    (c : Cache) {sizeMax : Nat} (backed : r.Live memory sizeMax)
    (budget : w.spent.toNat + w.remaining.toNat < 2^32) :
    (call write host dst memory r w c).map
        (fun (rest, paid, next, result) =>
          (rest.unread memory, paid.spent.toNat, paid.remaining.toNat,
           next.view, result)) =
      (do
        let flag :: tail := r.unread memory | none
        guard (25 ≤ w.remaining.toNat)
        let (bytes, next) ← c.view.fetch ctx flag
        let result ← write dst bytes
        return (tail, w.spent.toNat + 25, w.remaining.toNat - 25,
                next, result)) := by
  have reader := Reader.byte_spec backed
  cases source : r.unread memory with
  | nil =>
    rw [source] at reader
    cases byte : Reader.byte? memory r <;> simp_all [call]
  | cons f tail =>
    rw [source] at reader
    cases byte : Reader.byte? memory r with
    | none => simp [byte] at reader
    | some pair =>
      rcases pair with ⟨flag, rest⟩
      obtain ⟨rfl, _, restEq⟩ :
          flag = f ∧ rest.Live memory sizeMax ∧ rest.unread memory = tail :=
        by simpa [byte] using reader
      simp only [call, byte, Option.bind_some, bind, pure]
      by_cases funded : 25 ≤ w.remaining.toNat
      · obtain ⟨paid, charge, spent, remaining⟩ :=
          Charge.debit_accounting w 25 budget funded
        have cost : imported.val.cost = 25 := rfl
        simp only [cost, charge, Option.bind_some, guard, funded, if_true, pure]
        rw [← lookup_view host ctx faithful c]
        cases digest : lookup host c flag with
        | none => rfl
        | some v =>
          rcases v with ⟨d, newCache⟩
          have width : d.val.take imported.val.width = d.val :=
            List.take_of_length_le (by exact Nat.le_of_eq d.property)
          simp only [Option.map_some, Option.bind_some, width]
          cases write dst d.val <;> simp [restEq, spent, remaining]
      · have cost : imported.val.cost = 25 := rfl
        simp [cost, Charge.debit_eq, Nat.lt_of_not_ge funded, funded,
          guard, failure]

/-- Instantiating the write interface with the VM destination operation
yields the existing cached opcode semantics and the exact remaining code. -/
theorem native_call (host : HostDigest) (ctx : Context)
    (faithful : ∀ site f,
      (host site f).map Subtype.val = ctx.sighash site.toNat f)
    (st : Machine) (header : UInt8) (memory : Bytes) (r : Reader)
    (w : Charge.Work) (c : Cache) {sizeMax : Nat}
    (backed : r.Live memory sizeMax) (work : st.work = w.remaining.toNat)
    (budget : w.spent.toNat + w.remaining.toNat < 2^32) :
    let paid : Machine := {st with work := w.remaining.toNat - 25}
    (call paid.write host (header.toNat % 16) memory r w c).map
        (fun (rest, _, next, result) =>
          (rest.unread memory, result, next.view)) =
      (do
        let flag :: tail := r.unread memory | none
        let (result, next) ← c.view.sighash ctx st header flag
        return (tail, result, next)) := by
  intro paid
  have eq := congrArg
    (Option.map (fun (rest, _, _, next, result) => (rest, result, next)))
    (call_eq paid.write host ctx faithful (header.toNat % 16)
      memory r w c backed budget)
  rw [Option.map_map] at eq
  refine eq.trans ?_
  cases r.unread memory with
  | nil => rfl
  | cons flag tail =>
    by_cases funded : 25 ≤ w.remaining.toNat
    · simp only [DigestCache.sighash, Machine.debit, work, funded, guard,
        if_true, pure, bind, Option.bind_some]
      cases c.view.fetch ctx flag with
      | none => rfl
      | some v =>
        rcases v with ⟨bytes, next⟩
        simp only [Option.bind_some]
        cases paid.write (header.toNat % 16) bytes with
        | none => rfl
        | some result => rfl
    · simp [DigestCache.sighash, Machine.debit, work, funded, guard, failure]

end RegScript.CSource.Sighash
