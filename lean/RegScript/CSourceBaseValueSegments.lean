import RegScript.CSourceBaseValueCursor
import RegScript.CSourceBaseValueGroup

namespace RegScript.CSource.Segments
open VM CellWrite MixedExec

private def appendLines (n : Nat) := [
  "static _Bool append_segment(Machine *m, uint8_t selector, RsSpan parts[64], size_t *used) {",
  "    if (selector >= 128 && selector <= 191) {", "        unsigned int k = selector - 128 + 1;",
  "        if (k > m->main_count || *used + k > " ++ toString n ++ ")", "            return 0;",
  "        m->main_count -= (uint16_t)k;", "        for (unsigned int j = 0; j < k; ++j) {",
  "            uint16_t id = m->w->order[m->main_count + j];",
  "            if (!read_cell(m, RS_REGISTERS + id, &parts[(*used)++]))", "                return 0;",
  "            release_cell(m, id);", "        }", "    } else {",
  "        if (*used == " ++ toString n ++ " || !rs_source(m, selector, &parts[*used]))", "            return 0;",
  "        ++*used;", "    }", "    return 1;", "}"]

private def appendBody : {n : Nat // (cMemoryFunction! "append_segment") = String.intercalate "\n" (appendLines n)} :=
  ⟨64, by decide +kernel⟩

private def segmentLines (n : Nat) := [
  "_Bool rs_segments(Machine *m, Reader *r, RsSpan parts[64], size_t *count) {", "    uint8_t n;",
  "    if (!rs_byte(r, &n) || n > " ++ toString n ++ " || !debit(m, units(n, 8)))", "        return 0;",
  "    size_t used = 0;", "    for (unsigned int i = 0; i < n; ++i) {", "        uint8_t selector;",
  "        if (!rs_byte(r, &selector) || !append_segment(m, selector, parts, &used))", "            return 0;",
  "    }", "    *count = used;", "    return debit(m, units(used, 8));", "}"]

private def segmentBody : {n : Nat // (cMemoryFunction! "rs_segments") = String.intercalate "\n" (segmentLines n)} :=
  ⟨64, by decide +kernel⟩

private def walk (e : Env σ) (ord : Option UInt8) : Nat → State σ → List Bytes → Option (List Bytes × State σ)
  | 0, s, parts => some (parts,s)
  | left+1, s, parts => do
    let (sel, code) ← Reader.byte? e.program s.code
    if 128 ≤ sel.toNat && sel.toNat ≤ 191 then
      let k := sel.toNat - 128 + 1
      guard (k ≤ s.cells.mainCount.toNat ∧ parts.length + k ≤ appendBody.val)
      let (vs, cells) ← group e s.cells k
      walk e ord left {s with cells, code} (parts ++ vs)
    else if parts.length = appendBody.val then none
    else
      let v ← BaseValue.source e s ord sel
      walk e ord left {s with code} (parts ++ [v])

private theorem collect_regs {a b : Machine} (regs : a.registers = b.registers) (ord : Option Nat)
    (sels : Bytes) (stack parts : List Bytes) :
    collectSegments a ord sels stack parts = collectSegments b ord sels stack parts := by
  induction sels generalizing stack parts with
  | nil => rfl
  | cons sel sels ih =>
    have src : a.source ord sel = b.source ord sel := by simp only [Machine.source, regs]
    simp only [collectSegments, src, ih]

private theorem walk_eq (e : Env σ) (ord : Option UInt8) (sels tail : Bytes) (s : State σ)
    (parts : List Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    (room : parts.length ≤ 64) (wire : s.code.unread e.program = sels ++ tail) :
    Option.Rel (fun (vs,n) (bs,stack) => vs = bs ∧ vs.length ≤ 64 ∧ n.code.unread e.program = tail ∧
      n.code.len = s.code.len ∧ Valid e n sizeMax budget ∧ view e n = {view e s with stack})
      (walk e ord sels.length s parts)
      (collectSegments (view e s) (ord.map UInt8.toNat) sels (view e s).stack parts) := by
  induction sels generalizing s parts with
  | nil => exact .some ⟨rfl, room, wire, rfl, good, rfl⟩
  | cons sel sels ih =>
    obtain ⟨read, live, rest⟩ := BaseValue.advance good.1 wire
    obtain ⟨rc, rs, ⟨free, owns⟩, res, balance, cache⟩ := good
    have depth : (view e s).stack.length = s.cells.mainCount.toNat := by
      simp [view, BaseExec.machine, Native.Store.view, Native.Store.mainIds, Dest.observe]
    dsimp (config := {instances := true}) only [List.length_cons, walk, appendBody]
    simp only [read, bind, Option.bind_some, collectSegments,
      Bool.and_eq_true, decide_eq_true_eq, depth]
    by_cases grouped : 128 ≤ sel.toNat ∧ sel.toNat ≤ 191
    · let k := sel.toNat - 128 + 1
      by_cases fits : k ≤ s.cells.mainCount.toNat ∧ parts.length + k ≤ 64
      · obtain ⟨vs, cells, result, ordered, owned, resident, model⟩ :=
          group_eq e s.cells k
            {s.base with
              work := s.work.remaining.toNat
              site := s.cache.site.toNat
              stream := s.stream.unread e.witness} owns res fits.1
        change vs = ((view e s).stack.take k).reverse at ordered
        let next := {s with cells, code := s.code.skip 1}
        have model' : view e next = {view e s with stack := (view e s).stack.drop k} := model
        have fresh : Valid e next sizeMax budget := ⟨live,rs,owned,resident,balance,cache⟩
        have len : vs.length = k := by
          rw [ordered, List.length_reverse, List.length_take, depth, Nat.min_eq_left fits.1]
        have recur := ih next (parts ++ vs) fresh (by simp [len, fits.2]) rest
        have eq := collect_regs (a := view e next) (b := view e s) (by rw [model']) (ord.map UInt8.toNat)
          sels (view e next).stack (parts ++ vs)
        rw [eq, model'] at recur
        simp only [if_pos grouped, show sel.toNat-128+1 = k from rfl, guard, if_pos fits, pure,
          Option.bind_some, result]
        rw [← ordered]
        simpa only [next, show (s.code.skip 1).len = s.code.len from rfl] using recur
      · simp [guard, grouped, show sel.toNat-128+1 = k from rfl, fits, failure]
    · by_cases space : parts.length < 64
      · have ne : parts.length ≠ 64 := by omega
        have collect : (guard (parts.length < 64) : Option Unit) = some () := if_pos space
        simp only [if_neg grouped, collect, Option.bind_some]
        rw [if_neg ne]
        rw [BaseValue.source_eq e s ord sel ⟨rc,rs,⟨free,owns⟩,res,balance,cache⟩]
        cases lookup : (view e s).source (ord.map UInt8.toNat) sel with
        | none => exact .none
        | some bs =>
          have recur := ih {s with code := s.code.skip 1} (parts ++ [bs])
            ⟨live,rs,⟨free,owns⟩,res,balance,cache⟩ (by simp; omega) rest
          have unchanged : view e {s with code := s.code.skip 1} = view e s := rfl
          simpa only [Option.bind_some, unchanged, show (s.code.skip 1).len = s.code.len from rfl] using recur
      · have full : parts.length = 64 := by omega
        simp [guard, grouped, full, failure]

def call (e : Env σ) (s : State σ) (ord : Option UInt8) : Option (List Bytes × State σ) := do
  let (count, code) ← Reader.byte? e.program s.code
  guard (count.toNat ≤ segmentBody.val)
  let paid ← BaseValue.pay {s with code} (Charge.spanUnits e.abi count.toNat 8)
  let (parts, done) ← walk e ord count.toNat paid []
  let after ← BaseValue.pay done (Charge.spanUnits e.abi parts.length 8)
  return (parts, after)

private theorem bind_rel {l : Option α} {r : Option β} {a : α → Option γ} {b : β → Option δ}
    {R : α → β → Prop} {T : γ → δ → Prop} (h : Option.Rel R l r)
    (step : ∀ x y, R x y → Option.Rel T (a x) (b y)) : Option.Rel T (l.bind a) (r.bind b) := by
  cases h with
  | none => exact .none
  | some rel => exact step _ _ rel

theorem call_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (count : UInt8) (sels tail : Bytes)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (size : sels.length = count.toNat) (wire : s.code.unread e.program = count :: sels ++ tail) :
    Option.Rel (fun (parts,next) (vmParts,vmNext) => parts = vmParts ∧ next.code.unread e.program = tail ∧
      next.code.len = s.code.len ∧ Valid e next sizeMax budget ∧ view e next = vmNext)
      (call e s ord) (VM.segments (view e s) (ord.map UInt8.toNat) count sels) := by
  obtain ⟨read, live, rest⟩ := BaseValue.advance good.1 wire
  let next := {s with code := s.code.skip 1}
  have nextGood : Valid e next sizeMax budget := ⟨live,good.2⟩
  have same : view e next = view e s := rfl
  rw [segments_forward]
  unfold call
  simp only [read, bind, Option.bind_some, segmentBody, ← size, beq_self_eq_true, Bool.true_and]
  by_cases legal : sels.length ≤ 64
  · have cost := Charge.spanUnits_eq e.abi sels.length (by omega)
    simp only [guard, legal, decide_true, ↓reduceIte, pure, Option.bind_some, cost]
    have charge := BaseValue.pay_eq e next (units sels.length) nextGood small
    rw [same] at charge
    apply bind_rel charge
    intro paid vmPaid paidRel
    obtain ⟨code, fresh, observed⟩ := paidRel
    have suffix : paid.code.unread e.program = sels ++ tail := by rw [code]; exact rest
    have walked := walk_eq e ord sels tail paid [] fresh (by decide) suffix
    rw [observed] at walked
    apply bind_rel walked
    rintro ⟨parts,done⟩ ⟨bs,stack⟩ ⟨rfl,cap,unread,len,valid,doneVm⟩
    dsimp only
    rw [Charge.spanUnits_eq _ _ (by omega)]
    have last := BaseValue.pay_eq e done (units parts.length) valid small
    rw [doneVm] at last
    by_cases funded : units parts.length ≤ vmPaid.work
    · simp only [Machine.debit, funded, ↓reduceIte] at last ⊢
      cases ran : BaseValue.pay done (units parts.length) with
      | none => rw [ran] at last; cases last
      | some after =>
        rw [ran] at last
        obtain ⟨cursor, ok, agrees⟩ := Option.rel_some_some.mp last
        exact .some ⟨rfl, cursor ▸ unread, by rw [cursor, len, code]; rfl, ok, agrees⟩
    · simp only [Machine.debit, funded, ↓reduceIte] at last ⊢
      cases ran : BaseValue.pay done (units parts.length) with
      | none => exact .none
      | some _ => rw [ran] at last; cases last
  · simp [guard, legal, failure]

private theorem walk_len (e : Env σ) (ord : Option UInt8) (n : Nat) (s : State σ)
    (parts vs : List Bytes) (next : State σ) (result : walk e ord n s parts = some (vs,next)) :
    next.code.len = s.code.len := by
  induction n generalizing s parts with
  | zero => cases result; rfl
  | succ n ih =>
    simp only [walk, bind, Option.bind_eq_some_iff, Prod.exists] at result
    obtain ⟨sel, code, read, finish⟩ := result
    split at finish
    · simp only [Option.bind_eq_some_iff, Prod.exists] at finish
      obtain ⟨_, _, _, _, _, rest⟩ := finish
      exact (ih _ _ rest).trans (BaseValue.byte_len read)
    · split at finish
      · contradiction
      · simp only [Option.bind_eq_some_iff] at finish
        obtain ⟨_, _, rest⟩ := finish
        exact (ih _ _ rest).trans (BaseValue.byte_len read)

theorem call_len {e : Env σ} {s next : State σ} {ord : Option UInt8} {parts : List Bytes}
    (done : call e s ord = some (parts,next)) : next.code.len = s.code.len := by
  simp only [call, bind, Option.bind_eq_some_iff, Prod.exists] at done
  obtain ⟨count, code, read, _, _, paid, first, vs, st, walkResult, after, last, eq⟩ := done
  cases eq
  rw [BaseValue.pay_code last, walk_len _ _ _ _ _ _ _ walkResult, BaseValue.pay_code first]
  exact BaseValue.byte_len read

end RegScript.CSource.Segments
