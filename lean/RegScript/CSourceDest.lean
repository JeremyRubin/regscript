import RegScript.CSourceWrite

namespace RegScript.CSource.Dest
open CellWrite

/-- The Machine words and workspace order array observed by destination writes.
Payload bytes and length words use the physical write_cell memory model. -/
structure State (σ : Type) where
  memory : Memory σ
  used : UInt16
  freeHead : UInt16
  mainCount : UInt16
  altCount : UInt16
  order : Nat → UInt16

def observe (d : Decoder σ) (l : Layout) (q : State σ) : Native.Store :=
  { cells := ⟨q.used.toNat, q.freeHead.toNat, fun i => (q.memory.length (15+i)).toNat⟩
    mainCount := q.mainCount.toNat, altCount := q.altCount.toNat
    order := fun i => (q.order i).toNat
    value := fun i => if i < 1000 then slotValue d l q.memory (15+i) else []
    registers := fun r => slotValue d l q.memory r.val }

/-- All cell addresses are backed by the ordinary fully resident workspace.
The allocator ownership invariant lives independently in Native.Store.Valid. -/
structure Resident (l : Layout) (m : Memory σ) : Prop where
  width : l.width = 520
  slots : slotCount ≤ l.residentSlots
  backing : ∀ i, i < slotCount → (l.ptr i).offset + l.width ≤ m.capacity (l.ptr i).block

/-- A single contiguous payload allocation suffices for all resident offsets.
The layout premise can be established without checking cells individually. -/
theorem Resident.of_allocation {l : Layout} {m : Memory σ} (width : l.width = 520)
    (slots : slotCount ≤ l.residentSlots)
    (capacity : l.payload.offset + slotCount * 520 ≤ m.capacity l.payload.block) : Resident l m := by
  refine ⟨width, slots, ?_⟩
  intro i hi
  have res : l.resident i := Or.inr (Nat.lt_of_lt_of_le hi slots)
  change i < 1015 at hi
  have extent := Nat.mul_le_mul_right 520 (show i+1 ≤ 1015 from hi)
  have small : i*520 < 2^32 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right 520 (Nat.le_of_lt hi)) (by decide)
  rw [Nat.add_mul, Nat.one_mul] at extent
  simpa [Layout.ptr, res, Layout.inlinePtr, Pointer.add, width, Nat.mod_eq_of_lt small,
    Nat.add_assoc] using Nat.le_trans (Nat.add_le_add_left extent l.payload.offset) capacity

private structure Body (α : Type) (src : String) (render : α → String) where
  code : α
  source : src = render code

private def allocText (literal : String) :=
  "static uint16_t alloc_cell(Machine *m) {\n    if (m->free_head == " ++ literal ++
  ")\n        return m->used++;\n    uint16_t id = m->free_head;\n" ++
  "    m->free_head = m->w->length[RS_REGISTERS + id];\n    return id;\n}"

private def allocEnd : {n : Nat // [toString n, "(" ++ toString n ++ ")"].any (fun literal =>
    cMemoryFunction! "alloc_cell" == allocText literal) = true} := ⟨65535, by decide +kernel⟩

private structure PushBody where
  equalOnly : Bool
  countPosition : Bool

private def pushText (b : PushBody) :=
  "static _Bool push(Machine *m, _Bool alt, RsSpan value) {\n" ++
  "    if (value.len > RS_VALUE_BYTES || m->main_count + m->alt_count " ++ (if b.equalOnly then "==" else ">=") ++
  " RS_STACK_LIMIT)\n        return 0;\n    uint16_t id = alloc_cell(m);\n" ++
  "    size_t pos = alt ? RS_STACK_LIMIT - 1 - " ++
  (if b.countPosition then "m->alt_count++ : m->main_count++;" else "++m->alt_count : ++m->main_count;") ++
  "\n    m->w->order[pos] = id;\n    return write_cell(m, RS_REGISTERS + id, value);\n}"

private def pushBody : Body PushBody (cMemoryFunction! "push") pushText :=
  ⟨⟨true, true⟩, by decide +kernel⟩

private structure Route where
  alternate : Bool
  reject : Bool

private def routeText (b : Route) :=
  "_Bool rs_write_value(Machine *m, unsigned int dst, RsSpan value) {\n" ++
  "    if (dst == RS_REGISTERS)\n        return push(m, " ++ (if b.alternate then "1" else "0") ++
  ", value);\n    if (dst >= RS_REGISTERS || value.len > RS_VALUE_BYTES)\n        return " ++
  (if b.reject then "1" else "0") ++ ";\n    return write_cell(m, dst, value);\n}"

private def route : Body Route (cMemoryFunction! "rs_write_value") routeText :=
  ⟨⟨false, false⟩, by decide +kernel⟩

private def regCount : Nat := cEnumValue! "RS_REGISTERS"
private def stackLimit : Nat := cEnumValue! "RS_STACK_LIMIT"
private def valueLimit : Nat := cEnumValue! "RS_VALUE_BYTES"

def allocate (q : State σ) : UInt16 × State σ :=
  if q.freeHead.toNat = allocEnd.val then (q.used, {q with used := q.used + 1})
  else (q.freeHead, {q with freeHead := q.memory.length (regCount + q.freeHead.toNat)})

private def prepare (q : State σ) (alt : Bool) : UInt16 × State σ :=
  let (id, a) := allocate q
  let main := if alt then a.mainCount else a.mainCount + 1
  let other := if alt then a.altCount + 1 else a.altCount
  let pos := if alt then stackLimit - 1 - (if pushBody.code.countPosition then a.altCount else other).toNat
    else (if pushBody.code.countPosition then a.mainCount else main).toNat
  (id, {a with
    mainCount := main, altCount := other
    order := fun j => if j = pos then id else a.order j})

private def cell (p : Providers σ) (l : Layout) (q : State σ) (slot : Nat) (v : Span) :=
  (CellWrite.call p l q.memory slot v).map fun (ok, memory) => (ok, {q with memory})

def push (p : Providers σ) (l : Layout) (q : State σ) (alt : Bool) (v : Span) :=
  let count := q.mainCount.toNat + q.altCount.toNat
  let full := if pushBody.code.equalOnly then count = stackLimit else count ≥ stackLimit
  if v.len > valueLimit ∨ full then some (false, q) else
    let (id, ready) := prepare q alt
    cell p l ready (regCount + id.toNat) v

def call (p : Providers σ) (l : Layout) (q : State σ) (dst : Nat) (v : Span) :=
  if dst = regCount then push p l q route.code.alternate v
  else if dst ≥ regCount ∨ v.len > valueLimit then some (route.code.reject, q)
  else cell p l q dst v

private def replace (s : Native.Store) (slot : Nat) (bs : Bytes) : Native.Store :=
  {s with
    cells.lengthAt := fun j => if 15+j = slot then bs.length else s.cells.lengthAt j
    value := fun j => if 15+j = slot then bs else s.value j
    registers := fun r => if r.val = slot then bs else s.registers r}

private theorem bytes_length {v : Span} {m : Memory σ} (valid : v.valid m) :
    (v.bytes m).length = v.len := by
  cases vp : v.data with
  | none =>
    have eq : v.len = 0 := by simpa [Span.valid, vp] using valid
    simp [Span.bytes, vp, eq]
  | some ptr => simp [Span.bytes, vp, readBytes]

private theorem inline_length (m : Memory σ) (ptr : Pointer) (slot : Nat) (v : Span) (j : Nat) :
    (inlineWrite m ptr slot v).length j = if j = slot then v.len.toUInt16 else m.length j := by
  cases vp : v.data <;> simp [inlineWrite, vp, Memory.setLength]

private theorem cell_eq (p : Providers σ) (d : Decoder σ) (l : Layout) (q : State σ)
    (v : Span) (h : Resident l q.memory) (valid : v.valid q.memory) (size : v.len ≤ 520)
    (slot : Nat) (bounded : slot < slotCount) :
    ∃ next, cell p l q slot v = some (true, next) ∧
      observe d l next = replace (observe d l q) slot (v.bytes q.memory) ∧ Resident l next.memory := by
  have resident (i : Nat) (hi : i < slotCount) : l.resident i := Or.inr (Nat.lt_of_lt_of_le hi h.slots)
  have short : v.len ≤ l.width := h.width ▸ size
  have fits := Nat.le_trans (Nat.add_le_add_left short _) (h.backing slot bounded)
  let updated := inlineWrite q.memory (l.ptr slot) slot v
  obtain ⟨result, obs⟩ := resident_replaces p d l q.memory slot v (resident _ bounded) bounded valid short
    (by omega) fits
  have atSlot (j : Nat) (hj : j < slotCount) :
      slotValue d l updated j = if j = slot then v.bytes q.memory else slotValue d l q.memory j :=
    obs j (fun ne => l.resident_apart (resident _ bounded) (resident _ hj) bounded hj (Nat.le_of_eq h.width) ne.symm)
  refine ⟨{q with memory := updated}, by simp [cell, updated, result], ?_, ?_⟩
  · unfold observe replace
    congr 1
    · congr 1
      funext j
      rw [inline_length, bytes_length valid]
      split <;> first | rfl | exact Nat.mod_eq_of_lt (by omega)
    · funext j
      by_cases lim : j < 1000
      · simp [lim, atSlot (15+j) (by change 15+j < 1015; omega)]
      · have ne : 15 + j ≠ slot := by change slot < 1015 at bounded; omega
        simp [lim, ne]
    · funext r
      exact atSlot _ (by have := r.isLt; change r.val < 1015; omega)
  · refine ⟨h.width, h.slots, ?_⟩
    intro i hi
    cases vp : v.data <;> simpa [updated, inlineWrite, vp, Memory.setLength] using h.backing i hi

private theorem incr {x : UInt16} (bound : x.toNat ≤ 1000) : (x+1).toNat = x.toNat+1 := by
  simp [UInt16.toNat_add, Nat.mod_eq_of_lt (show x.toNat+1 < 65536 by omega)]

private theorem prepare_mem (q : State σ) (alt : Bool) : (prepare q alt).2.memory = q.memory := by
  by_cases last : q.freeHead.toNat = allocEnd.val <;> simp [prepare, allocate, last]

private theorem prepare_eq (d : Decoder σ) (l : Layout) (q : State σ) (bs : Bytes) (alt : Bool)
    (used : q.used.toNat ≤ 1000) (main : q.mainCount.toNat ≤ 1000) (other : q.altCount.toNat ≤ 1000) :
    let (id, next) := prepare q alt
    id.toNat = ((observe d l q).cells.acquire bs.length).1 ∧
      replace (observe d l next) (15 + id.toNat) bs = (observe d l q).push alt bs := by
  have apart (r : Register) (i : UInt16) : r.val ≠ 15+i.toNat := by have := r.isLt; omega
  have castIf (c : Prop) [Decidable c] (a b : UInt16) :
      (if c then a else b).toNat = if c then a.toNat else b.toNat := by split <;> rfl
  cases alt <;> by_cases empty : q.freeHead.toNat = 65535 <;>
    simp [prepare, allocate, allocEnd, pushBody, regCount, replace, observe, Native.Store.push,
      Native.Cells.acquire, Native.Cells.setLength, empty, incr used, incr main, incr other, stackLimit, apart, castIf] <;> rfl

theorem depth_le (d : Decoder σ) (l : Layout) (q : State σ) (free : List Nat)
    (h : (observe d l q).Valid free) : q.mainCount.toNat + q.altCount.toNat ≤ 1000 := by
  have part := h.owners.partition.length_eq
  simp [Native.Store.mainIds, Native.Store.altIds, observe] at part
  have cap := h.owners.capacity
  change q.used.toNat ≤ 1000 at cap
  omega

theorem push_eq (p : Providers σ) (d : Decoder σ) (l : Layout) (q : State σ) (alt : Bool)
    (v : Span) (free : List Nat) (valid : (observe d l q).Valid free) (resident : Resident l q.memory)
    (live : v.valid q.memory) (size : v.len ≤ 520) (room : q.mainCount.toNat + q.altCount.toNat < 1000) :
    ∃ next, push p l q alt v = some (true, next) ∧
      observe d l next = (observe d l q).push alt (v.bytes q.memory) ∧ Resident l next.memory := by
  let a := prepare q alt
  have mem : a.2.memory = q.memory := prepare_mem q alt
  have cap : q.used.toNat ≤ 1000 := valid.owners.capacity
  obtain ⟨id, address⟩ := prepare_eq d l q (v.bytes q.memory) alt cap (by omega) (by omega)
  have space : ((observe d l q).mainIds ++ (observe d l q).altIds).length < 1000 := by
    simpa [Native.Store.mainIds, Native.Store.altIds, observe] using room
  have allocated := (Native.Cells.acquire_owns valid.owners space (v.bytes q.memory).length).1
  change ((observe d l q).cells.acquire (v.bytes q.memory).length).1 < 1000 at allocated
  change a.1.toNat = ((observe d l q).cells.acquire (v.bytes q.memory).length).1 at id
  rw [← id] at allocated
  have bound : 15 + a.1.toNat < slotCount := by change 15 + a.1.toNat < 1015; omega
  obtain ⟨next, written, obs, ready⟩ := cell_eq p d l a.2 v (mem ▸ resident) (mem ▸ live) size _ bound
  refine ⟨next, ?_, ?_, ready⟩
  · simpa [push, pushBody, stackLimit, valueLimit, regCount, Nat.not_lt_of_ge size,
      show q.mainCount.toNat + q.altCount.toNat ≠ 1000 by omega, a] using written
  · rw [obs, mem]
    exact address

theorem push_full (p : Providers σ) (l : Layout) (q : State σ) (alt : Bool) (v : Span)
    (full : q.mainCount.toNat + q.altCount.toNat = 1000) : push p l q alt v = some (false,q) := by
  simp [push, pushBody, stackLimit, full]

private theorem replace_reg (s : Native.Store) (dst : Nat) (bs : Bytes) (reg : dst < 15) :
    replace s dst bs = {s with registers := fun r => if r.val = dst then bs else s.registers r} := by
  have apart (j : Nat) : 15+j ≠ dst := by omega
  simp [replace, apart]

/-- A complete destination call on an ordinary resident workspace agrees with
Native.Store.write. Rejection leaves the entire physical state unchanged, and
success preserves resident backing for subsequent calls. -/
theorem refines_store (p : Providers σ) (d : Decoder σ) (l : Layout) (q : State σ)
    (dst : Nat) (v : Span) (free : List Nat) (valid : (observe d l q).Valid free)
    (resident : Resident l q.memory) (live : v.valid q.memory) :
    match (observe d l q).write dst (v.bytes q.memory) with
    | none => call p l q dst v = some (false, q)
    | some s => ∃ next, call p l q dst v = some (true, next) ∧ observe d l next = s ∧
        Resident l next.memory := by
  have len := bytes_length live
  have depth := depth_le d l q free valid
  by_cases size : v.len ≤ 520
  · by_cases stack : dst = 15
    · subst dst
      by_cases room : q.mainCount.toNat + q.altCount.toNat < 1000
      · obtain ⟨next, result, eq, backing⟩ := push_eq p d l q false v free valid resident live size room
        simp [Native.Store.write, len, size, observe, room, guard, call, route, regCount]
        exact ⟨next, result, eq, backing⟩
      · have full : q.mainCount.toNat + q.altCount.toNat = 1000 := by omega
        simp [Native.Store.write, len, size, observe, guard, call, regCount, push,
          pushBody, stackLimit, full, failure]
    · by_cases reg : dst < 15
      · have bound : dst < slotCount := by change dst < 1015; omega
        obtain ⟨next, result, eq, backing⟩ := cell_eq p d l q v resident live size dst bound
        rw [replace_reg _ _ _ reg] at eq
        simp [Native.Store.write, len, size, reg, guard]
        refine ⟨next, ?_, eq, backing⟩
        simpa [call, route, regCount, valueLimit, stack, reg, Nat.not_le.mpr reg, Nat.not_lt_of_ge size]
          using result
      · simp [Native.Store.write, len, size, stack, reg, guard, failure, call, route, regCount,
          Nat.le_of_not_gt reg]
  · by_cases stack : dst = 15 <;>
      simp [Native.Store.write, len, size, stack, guard, failure, call, route, regCount, valueLimit,
        push, Nat.lt_of_not_ge size]

/-- Successful calls preserve both hypotheses required for the next write,
including the free-list tail after a stack allocation. -/
theorem preserves {p : Providers σ} {d : Decoder σ} {l : Layout} {q next : State σ}
    {dst : Nat} {v : Span} {free : List Nat} (valid : (observe d l q).Valid free)
    (resident : Resident l q.memory) (live : v.valid q.memory)
    (success : call p l q dst v = some (true, next)) :
    (observe d l next).Valid (if dst = 15 then free.tail else free) ∧ Resident l next.memory := by
  have result := refines_store p d l q dst v free valid resident live
  cases h : (observe d l q).write dst (v.bytes q.memory) with
  | none => rw [h] at result; simp [success] at result
  | some target =>
    rw [h] at result
    obtain ⟨state, physical, obs, ready⟩ := result
    rw [success] at physical
    cases physical
    exact ⟨obs ▸ Native.Store.write_valid valid h, ready⟩

/-- The observed result of production rs_write_value equals VM.Machine.write
for every destination, including stack selector 15 and invalid selectors. -/
theorem write_eq (p : Providers σ) (d : Decoder σ) (l : Layout) (q : State σ) (vm : VM.Machine)
    (dst : Nat) (v : Span) (free : List Nat) (valid : (observe d l q).Valid free)
    (resident : Resident l q.memory) (live : v.valid q.memory) :
    ((call p l q dst v).bind fun (ok, next) =>
      if ok then some ((observe d l next).view vm) else none) =
      ((observe d l q).view vm).write dst (v.bytes q.memory) := by
  have result := refines_store p d l q dst v free valid resident live
  rw [← Native.Store.write_eq valid]
  cases h : (observe d l q).write dst (v.bytes q.memory) with
  | none => rw [h] at result; simp [result]
  | some target =>
    rw [h] at result
    obtain ⟨next, out, obs, _⟩ := result
    simp [out, obs]

end RegScript.CSource.Dest
