import RegScript.CSource.Value.Sighash
import RegScript.CSource.Memory.Site
import RegScript.CSourceCharge
import RegScript.CSourceReaderCore
import RegScript.NativeCache

namespace RegScript.CSource.Sighash
open Native VM

/-- The cache comparison follows resolution of the instruction position. -/
def importedSelect : Tree :=
  let body := ValueOperand.handler "sighash" RestrictedC.Verifier.Value.importedSighash
  (body.get (by rfl))[8]'(by decide)

theorem select_site_source : Site.read importedSelect = some RestrictedC.selectSiteProgram :=
  (Site.read_iff _ _).mpr rfl

def siteWrites := (Site.read importedSelect).get (by rw [select_site_source]; rfl)

theorem site_writes : siteWrites = RestrictedC.selectSiteProgram :=
  Option.some.inj ((Option.some_get _).trans select_site_source)

abbrev Digest := { bytes : Bytes // bytes.length = 32 }

theorem output (d : Digest) : d.val.take program.width = d.val := by
  exact List.take_of_length_le (Nat.le_of_eq (d.property.trans digest_width.symm))

/-- The provider's successful call fills the 32 bytes of its output slot. -/
abbrev HostDigest := UInt32 → UInt8 → Option Digest

structure Cache where
  site : UInt32
  mask : UInt8
  slots : Fin 7 → Digest

abbrev Cache.view (c : Cache) : DigestCache := ⟨c.site, c.mask, fun i => (c.slots i).val⟩

def select (c : Cache) (site : UInt32) : Cache :=
  let (position, mask) := RestrictedC.runSite siteWrites site c.site c.mask
  {c with site := position, mask := mask}

theorem select_view (c : Cache) (site : UInt32) : (select c site).view = c.view.select site := by
  by_cases eq : c.site = site <;>
    simp [select, site_writes, RestrictedC.selectSiteProgram, RestrictedC.runSite, Cache.view,
      DigestCache.select, eq, Ne.symm]

private def index (b : RestrictedC.Verifier.Value.SighashSpec) (flag : UInt8) : Nat :=
  let f := flag.toUInt32
  if f.toNat ≤ b.smallLast then f.toNat
  else if b.largeFirst ≤ f.toNat ∧ f.toNat ≤ b.largeLast then (f - b.largeFirst.toUInt32 + b.bias.toUInt32).toNat
  else 7

theorem index_eq (flag : UInt8) : index program flag = (CCrypto.sighashSlot flag).toNat := by
  have body : program = ⟨25,3,129,131,4,32⟩ := by rfl
  rw [body]
  have table : ∀ i : Fin 256, index ⟨25,3,129,131,4,32⟩ i.val.toUInt8 = (CCrypto.sighashSlot i.val.toUInt8).toNat := by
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

def Cache.install (c : Cache) (i : Fin 7) (d : Digest) : Cache :=
  {c with mask := c.mask ||| (bit i.val).toUInt8,
          slots := fun j => if j.val = i.val then d else c.slots j}

/-- Both paths return the subscript of the final span. A miss publishes
the bit only after the callback fills that row. -/
def locate (host : HostDigest) (c : Cache) (flag : UInt8) : Option (Fin 7 × Cache) := do
  let i := index program flag
  if hi : i < 7 then
    let row : Fin 7 := ⟨i,hi⟩
    if c.mask.toUInt32 &&& bit i != 0 then return (row,c)
    let d ← host c.site flag
    return (row,c.install row d)
  else none

def lookup (host : HostDigest) (c : Cache) (flag : UInt8) :=
  (locate host c flag).map fun (i,next) => (next.slots i,next)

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
  unfold lookup locate
  simp only [index_eq]
  by_cases ok : (CCrypto.sighashSlot flag).toNat < 7
  · obtain ⟨hit, update⟩ := masks c.mask ⟨_, ok⟩
    simp only [Nat.toUInt8, UInt8.ofNat_toNat] at hit update
    simp only [cached, dif_pos ok, hit]
    split
    · rfl
    · cases provider c.site flag with
      | none => rfl
      | some d =>
        simp only [pure,bind,Option.bind_some,Option.map_some,Cache.install,update,if_true]
  · simp only [cached,dif_neg ok]; rfl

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

theorem lookup_view (host : HostDigest) (ctx : Context)
    (faithful : ∀ site f, (host site f).map Subtype.val = ctx.sighash site.toNat f)
    (c : Cache) (flag : UInt8) :
    (lookup host c flag).map (fun (d, n) => (d.val, n.view)) = c.view.fetch ctx flag := by
  rw [lookup_eq]
  change (cached host c flag).map _ = fetchAt (CCrypto.sighashSlot flag) c.view ctx flag
  unfold cached fetchAt
  generalize CCrypto.sighashSlot flag = i
  by_cases hi : i.toNat < 7
  · simp only [dif_pos hi, Cache.view]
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

/-- The operand reader is one byte past the header. The data field
is the start of the reader's span within the full program. -/
def headerOffset (r : Reader) := r.data.getD 0 + r.pos - 1

def position (r : Reader) (operand : UInt8) :=
  (codePosition (headerOffset r) operand).toUInt32

/-- A successful call reports the advanced program reader, both work
counters, the resident cache, and the result of the destination write.
Failure discards the scratch machine as in the verifier. -/
def call (write : Nat → Bytes → Option α) (host : HostDigest)
    (regs : Register → Bytes) (dst : Nat) (memory : Bytes) (r : Reader) (w : Charge.Work)
    (c : Cache) : Option (Reader × Charge.Work × Cache × α) := do
  let (operand, rest) ← Reader.byte? memory r
  let (ok, paid) ← Charge.debit program.cost w
  guard ok
  let flag ← hashType {registers := regs} operand
  let (digest, next) ← lookup host (select c (position r operand)) flag
  let result ← write dst (digest.val.take program.width)
  return (rest, paid, next, result)

/-- The reader and debit are the imported C functions. The two boundary
calls are the embedding's digest provider and the destination write. -/
theorem call_eq (write : Nat → Bytes → Option α) (host : HostDigest)
    (ctx : Context)
    (faithful : ∀ site f,
      (host site f).map Subtype.val = ctx.sighash site.toNat f)
    (regs : Register → Bytes) (dst : Nat) (memory : Bytes) (r : Reader) (w : Charge.Work)
    (c : Cache) {sizeMax : Nat} (backed : r.Live memory sizeMax)
    (budget : w.spent.toNat + w.remaining.toNat < 2^32) :
    (call write host regs dst memory r w c).map
        (fun (rest, paid, next, result) =>
          (rest.unread memory, paid.spent.toNat, paid.remaining.toNat,
           next.view, result)) =
      (do
        let operand :: tail := r.unread memory | none
        guard (25 ≤ w.remaining.toNat)
        let flag ← hashType {registers := regs} operand
        let (bytes, next) ← (c.view.select (position r operand)).fetch ctx flag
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
      rcases pair with ⟨operand, rest⟩
      obtain ⟨rfl, _, restEq⟩ :
          operand = f ∧ rest.Live memory sizeMax ∧ rest.unread memory = tail :=
        by simpa [byte] using reader
      simp only [call, byte, Option.bind_some, bind, pure]
      by_cases funded : 25 ≤ w.remaining.toNat
      · obtain ⟨paid, charge, spent, remaining⟩ :=
          Charge.debit_accounting w 25 budget funded
        simp only [Sighash.charge, charge, Option.bind_some, guard, funded, if_true, pure]
        cases resolved : hashType {registers := regs} operand with
        | none => rfl
        | some flag =>
          simp only [Option.bind_some]
          rw [← select_view, ← lookup_view host ctx faithful]
          cases digest : lookup host (select c (position r operand)) flag with
          | none => rfl
          | some v =>
            rcases v with ⟨d, newCache⟩
            simp only [Option.map_some, Option.bind_some, output]
            cases write dst d.val <;> simp [restEq, spent, remaining]
      · simp [Sighash.charge, Charge.debit_eq, Nat.lt_of_not_ge funded, funded,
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
    (call paid.write host st.registers (header.toNat % 16) memory r w c).map
        (fun (rest, _, next, result) =>
          (rest.unread memory, result, next.view)) =
      (do
        let operand :: tail := r.unread memory | none
        let flag ← hashType {registers := st.registers} operand
        let (result, next) ← (c.view.select (position r operand)).sighash ctx st header flag
        return (tail, result, next)) := by
  intro paid
  have eq := congrArg
    (Option.map (fun (rest, _, _, next, result) => (rest, result, next)))
    (call_eq paid.write host ctx faithful st.registers (header.toNat % 16)
      memory r w c backed budget)
  rw [Option.map_map] at eq
  refine eq.trans ?_
  cases r.unread memory with
  | nil => rfl
  | cons operand tail =>
    by_cases funded : 25 ≤ w.remaining.toNat
    · simp only [DigestCache.sighash, Machine.debit, work, funded, guard,
        if_true, pure, bind, Option.bind_some]
      cases resolved : hashType {registers := st.registers} operand with
      | none => rfl
      | some flag =>
        simp only [Option.bind_some]
        cases (c.view.select (position r operand)).fetch ctx flag with
        | none => rfl
        | some v =>
          rcases v with ⟨bytes, next⟩
          simp only [Option.bind_some]
          cases paid.write (header.toNat % 16) bytes with
          | none => rfl
          | some result => rfl
    · simp [DigestCache.sighash, Machine.debit, work, funded, guard, failure]

end RegScript.CSource.Sighash
