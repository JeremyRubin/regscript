import WalkExecAllMoveBankData
import PushBank

/-! A bank MOVE borrows a live slot until deque_push copies its bytes.
  A free slot in the same bank has a distinct ring index. Other banks
  occupy disjoint intervals of the payload arena. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open SourceOp PushOp

variable {domain : Nat → Prop} {v : Registers} {m : RAM}
  {lengths arena first next i j p row : Nat} {b c : ReleaseDirectory.Bank}
  {bank source : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank} {xs : List UInt8}

/-- Bank zero owns its own length table when present. A source
    in another row must also lie outside that table. -/
def OtherBanks (domain : Nat → Prop) (v : Registers) (m : RAM) (lengths arena : Nat)
    (banks : List ReleaseMachine.Bank) (b : ReleaseDirectory.Bank) :=
  ∀ id source, id ≠ 0 → banks[id]? = some source →
    ∃ c next, PushOp.Bank domain m (poolBase v+24 * id) lengths arena source c next ∧
      (b.endOffset ≤ c.offset ∨ c.endOffset ≤ b.offset) ∧
      (lengths ≠ 0 → lengths+2*b.capacity ≤ arena+c.offset ∨ arena+c.endOffset ≤ lengths)

theorem OtherBanks.sorted
    (solo : 1 < banks.length → lengths = 0)
    (rows : ∀ id source, id ≠ 0 → banks[id]? = some source →
      ∃ c next, PushOp.Bank domain m (poolBase v+24 * id) lengths arena source c next ∧
        b.endOffset ≤ c.offset) :
    OtherBanks domain v m lengths arena banks b := by
  intro id source other lookup
  obtain ⟨c, n, data, after⟩ := rows id source other lookup
  have := (List.getElem?_eq_some_iff.mp lookup).choose
  exact ⟨c, n, data, .inl after, fun table => (table (solo (by omega))).elim⟩

theorem OtherBanks.planned {start size : Nat} {decls : List ReleaseDirectory.Bank}
    (plan : ReleaseDirectory.Plan start decls size) (head : decls[0]? = some b)
    (solo : 1 < banks.length → lengths = 0)
    (rows : ∀ id source, id ≠ 0 → banks[id]? = some source →
      ∃ c next, PushOp.Bank domain m (poolBase v+24 * id) lengths arena source c next ∧
        decls[id]? = some c) :
    OtherBanks domain v m lengths arena banks b := by
  apply OtherBanks.sorted solo
  intro id source other lookup
  obtain ⟨c, n, data, declared⟩ := rows id source other lookup
  refine ⟨c, n, data, ?_⟩
  cases decls with
  | nil => contradiction
  | cons a tail =>
    have eq : a = b := Option.some.inj head
    subst a
    cases id with
    | zero => contradiction
    | succ i =>
      exact (List.pairwise_cons.mp (ReleaseDirectory.plan_pairwise plan)).1 c
        (List.mem_of_getElem? (show tail[i]? = some c from declared))

private theorem sameSlot
    (src : SourceOp.Row domain m row arena c next bank.values.length)
    (data : PushOp.Bank domain m row lengths arena bank b first) :
    payloadPtr c lengths (slotPtr arena c (Deque.index next j c.capacity)) =
      payloadPtr b lengths (slotPtr arena b (Deque.index first j b.capacity)) := by
  unfold payloadPtr slotPtr
  rw [← src.offset, ← src.capacity, ← src.start, ← src.width, ← src.stride,
    data.row.offset, data.row.capacity, data.row.start, data.row.width, data.row.stride]

private theorem differentSlot
    (data : PushOp.Bank domain m (poolBase v) lengths arena bank b first)
    (other : PushOp.Bank domain m row lengths arena source c next)
    (dest : i < b.capacity) (live : j < c.capacity) (size : xs.length ≤ c.width)
    (disjoint : b.endOffset ≤ c.offset ∨ c.endOffset ≤ b.offset)
    (table : lengths ≠ 0 → lengths+2*b.capacity ≤ arena+c.offset ∨ arena+c.endOffset ≤ lengths) :
    let dst := slotPtr arena b i
    let p := payloadPtr c lengths (slotPtr arena c j)
    fixedWidth lengths b = 1 ∨ p+xs.length ≤ header lengths i dst ∨ header lengths i dst+2 ≤ p := by
  have bound := other.slotBound (i := j) size
  have dstEnd := Nat.mul_le_mul_right b.stride dest
  have srcEnd := Nat.mul_le_mul_right c.stride live
  rw [Nat.succ_mul] at dstEnd srcEnd
  have dstWidth := data.stride
  simp only [ReleaseDirectory.Bank.endOffset, Nat.mul_comm b.stride b.capacity,
    Nat.mul_comm c.stride c.capacity] at disjoint table
  have start : arena+c.offset ≤ payloadPtr c lengths (slotPtr arena c j) := by
    unfold payloadPtr slotPtr
    split <;> omega
  dsimp only [header, slotPtr] at start bound ⊢
  by_cases inline : lengths = 0
  · by_cases fixed : b.stride = b.width
    · left; simp [fixedWidth, inline, fixed]
    rw [if_pos ⟨inline, fixed⟩] at dstWidth
    rw [if_pos inline]
    omega
  rw [if_neg inline]
  have := table inline
  omega

private theorem sameBank
    (head : banks[0]? = some bank) (found : banks[0]? = some source)
    (data : PushOp.Bank domain m (poolBase v) lengths arena bank b first)
    (dest : i < b.capacity)
    (src : SourceOp.Row domain m (poolBase v+24 * 0) arena c next source.values.length)
    (live : j < source.values.length) (size : source = bank → xs.length ≤ b.width) :
    let dest := slotPtr arena b i
    let p := payloadPtr c lengths (slotPtr arena c (Deque.index next j c.capacity))
    fixedWidth lengths b = 1 ∨ p+xs.length ≤ header lengths i dest ∨ header lengths i dest+2 ≤ p := by
  have eq := Option.some.inj (found.symm.trans head)
  subst source
  simp only [Nat.mul_zero, Nat.add_zero] at src
  rw [sameSlot src data]
  have srcValid := wrapped.small data.row.cursor (Nat.lt_of_lt_of_le live data.row.live)
  by_cases diff : i ≠ Deque.index first j b.capacity
  · exact data.apart dest srcValid diff (size rfl)
  -- A pop can free the source slot. Its own header still precedes the
  -- payload or lives in a separate table, and the copy allows aliasing.
  rw [show Deque.index first j b.capacity = i by omega]
  have bound := data.slotBound (i := i) (xs := xs) (size rfl)
  dsimp only [slotPtr, payloadPtr, header] at bound ⊢
  by_cases inline : lengths = 0
  · by_cases fixed : b.stride = b.width
    · left; simp [fixedWidth, inline, fixed]
    simp [inline, fixed]
  have := data.side inline
  have room := Nat.mul_le_mul_right b.stride dest
  rw [Nat.succ_mul] at room
  simp only [inline, false_and, ↓reduceIte] at bound ⊢
  omega

theorem BankPointer.apart (ptr : BankPointer domain v m lengths arena banks p xs)
    (head : banks[0]? = some bank)
    (data : PushOp.Bank domain m (poolBase v) lengths arena bank b first)
    (dest : i < b.capacity)
    (bounded : ∀ bank ∈ banks, ∀ xs ∈ bank.values, xs.length ≤ bank.shape.width)
    (other : OtherBanks domain v m lengths arena banks b) :
    let dest := slotPtr arena b i
    fixedWidth lengths b = 1 ∨ p+xs.length ≤ header lengths i dest ∨ header lengths i dest+2 ≤ p := by
  obtain ⟨id, source, j, desc, start, found, item, row, rfl⟩ := ptr
  have size := bounded source (List.mem_of_getElem? found) xs (List.mem_of_getElem? item)
  have live := (List.getElem?_eq_some_iff.mp item).choose
  by_cases same : id = 0
  · subst id
    apply sameBank head found data dest row live
    intro eq
    rw [eq, data.shape] at size
    exact size
  obtain ⟨c, next, src, disjoint, table⟩ := other id source same found
  rw [sameSlot row src]
  rw [src.shape] at size
  exact differentSlot data src dest
    (wrapped.small src.row.cursor (Nat.lt_of_lt_of_le live src.row.live)) size disjoint table

/-- With sorted extents a nonzero source starts beyond the destination
    bank. Only the target's width check is required for this case. -/
theorem BankPointer.apartSorted (ptr : BankPointer domain v m lengths arena banks p xs)
    (head : banks[0]? = some bank)
    (data : PushOp.Bank domain m (poolBase v) lengths arena bank b first)
    (free : bank.values.length < b.capacity) (accepted : bank.shape.accepts xs = true)
    (solo : 1 < banks.length → lengths = 0)
    (rows : ∀ id source, id ≠ 0 → banks[id]? = some source →
      ∃ c next, PushOp.Bank domain m (poolBase v+24 * id) lengths arena source c next ∧
        b.endOffset ≤ c.offset) :
    let i := Deque.index first bank.values.length b.capacity
    let dest := slotPtr arena b i
    fixedWidth lengths b = 1 ∨ p+xs.length ≤ header lengths i dest ∨ header lengths i dest+2 ≤ p := by
  obtain ⟨id, source, j, desc, start, found, item, row, rfl⟩ := ptr
  by_cases same : id = 0
  · subst id
    exact sameBank head found data (wrapped.small data.row.cursor free) row
      (List.getElem?_eq_some_iff.mp item).choose
      (fun _ => (data.accepts.mp accepted).1)
  obtain ⟨c, next, src, after⟩ := rows id source same found
  have := (List.getElem?_eq_some_iff.mp found).choose
  have inline := solo (by omega)
  rw [sameSlot row src]
  by_cases fixed : b.stride = b.width
  · left; simp [fixedWidth, inline, fixed]
  have stride := data.stride
  rw [if_pos ⟨inline, fixed⟩] at stride
  have endSlot := Nat.mul_le_mul_right b.stride (wrapped.small data.row.cursor free)
  rw [Nat.succ_mul] at endSlot
  rw [ReleaseDirectory.Bank.endOffset, Nat.mul_comm b.stride] at after
  right; right
  simp only [header, inline, ↓reduceIte, slotPtr, payloadPtr]
  split <;> omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
