import RegScript.CSourcePolicyAltPop
import RegScript.CSourcePolicyExecNumber

namespace RegScript.CSource.PolicyStack
open VM Native CellWrite MixedExec PolicyExec

private def stackBody (fortified : Bool) (width : Nat) := String.intercalate "\n" [
  "_Bool rs_stack_at(Machine *m, size_t index, _Bool remove, RsSpan *out) {",
  "    if (index >= m->main_count)", "        return 0;",
  "    size_t pos = m->main_count - 1 - index;", "    uint16_t *order = m->w->order;",
  "    uint16_t id = order[pos];", "    unsigned int slot = RS_REGISTERS + id;",
  "    if (!debit(m, units(m->w->length[slot], " ++ toString width ++ ") + (remove ? index : 0)) || !read_cell(m, slot, out))",
  "        return 0;", "    if (remove) {", if fortified then
    "        __builtin___memmove_chk(order + pos, order + pos + 1, index * sizeof (*order), __builtin_object_size(order + pos, 0));"
    else "        memmove(order + pos, order + pos + 1, index * sizeof (*order));",
  "        --m->main_count;", "        release_cell(m, id);", "    }", "    return 1;", "}"]

private def width : {n : Nat // (cMemoryFunction! "rs_stack_at") = stackBody false n ∨
    (cMemoryFunction! "rs_stack_at") = stackBody true n} := ⟨8, by decide +kernel⟩

private def cut (q : Dest.State σ) (pos : Nat) : Dest.State σ :=
  {q with mainCount := q.mainCount-1, order := fun j =>
    if pos ≤ j ∧ j < q.mainCount.toNat-1 then q.order (j+1) else q.order j}

def stackAt (e : Env σ) (s : State σ) (i : Nat) (take : Bool) (dst : Nat) : Option (State σ) := do
  let q := s.cells
  guard (i < q.mainCount.toNat)
  let pos := q.mainCount.toNat - 1 - i
  let id := q.order pos
  let slot := (cEnumValue! "RS_REGISTERS") + id.toNat
  let cost := Charge.spanUnits e.abi (q.memory.length slot).toNat width.val + if take then i else 0
  let w ← pay cost s.work
  let v ← Operand.readCell e.fetch e.layout q.memory slot
  let cells := if take then CellRelease.call (cut q pos) id else q
  writeBorrow e {s with work := w,cells} dst v

private theorem cut_eq (e : Env σ) (q : Dest.State σ) (i : Nat) {free : List Nat}
    (owns : (Dest.observe e.d e.layout q).Valid free) (bound : i < q.mainCount.toNat) :
    let pos := q.mainCount.toNat - 1 - i
    let out := CellRelease.call (cut q pos) (q.order pos)
    let model := (Dest.observe e.d e.layout q).takeAt i
    (∃ free', (Dest.observe e.d e.layout out).Valid free') ∧
      ∀ vm, (Dest.observe e.d e.layout out).view vm = model.view vm := by
  let pos := q.mainCount.toNat - 1 - i
  let model := (Dest.observe e.d e.layout q).takeAt i
  let pre := Dest.observe e.d e.layout (cut q pos)
  have count : pre.mainCount = model.mainCount := decCount _ (by omega)
  have order : pre.order = model.order := by
    funext j
    change (if _ then q.order (j+1) else q.order j).toNat = if _ then _ else _
    change (if pos ≤ j ∧ j < q.mainCount.toNat-1 then q.order (j+1) else q.order j).toNat =
      if pos ≤ j ∧ j < q.mainCount.toNat-1 then (q.order (j+1)).toNat else (q.order j).toNat
    split <;> rfl
  obtain ⟨valid,views⟩ := release_eq e (cut q pos) (q.order pos) model (Store.takeAt_valid owns i bound)
    rfl (by change pre.mainIds = model.mainIds; simp only [Store.mainIds,count,order])
    (by change pre.altIds = model.altIds; simp only [Store.altIds,order]; rfl) rfl rfl
  exact ⟨⟨_,valid⟩,views⟩

private theorem stackAt_eq (e : Env σ) (s : State σ) (dst i : Nat) (take : Bool)
    {max budget : Nat} (good : Valid e s max budget) (small : budget < 2^32)
    (bound : i < s.cells.mainCount.toNat) :
    Option.Rel (Post e (s.code.unread e.program) max budget) (stackAt e s i take dst) (do
      let item ← (view e s).stack[i]?
      let paid ← (view e s).debit (units item.length + if take then i else 0)
      (if take then {paid with stack := paid.stack.eraseIdx i} else paid).write dst item) := by
  obtain ⟨free,owns⟩ := good.2.2.1
  let old := Dest.observe e.d e.layout s.cells
  let pos := s.cells.mainCount.toNat - 1 - i
  let id := s.cells.order pos
  let base := {s.base with stream := s.stream.unread e.witness, work := s.work.remaining.toNat, site := s.cache.site.toNat}
  have idx : i < old.mainIds.length := by simpa [old,Store.mainIds,Dest.observe] using bound
  have hit : (view e s).stack[i]? = some (old.value id.toNat) := by
    change (old.mainIds.map old.value)[i]? = _
    rw [List.getElem?_map,List.getElem?_eq_getElem idx,Store.main_id]; rfl
  have member : id.toNat ∈ old.mainIds := by
    change old.indexedId i ∈ old.mainIds
    rw [← Store.main_id old i idx]; exact List.getElem_mem idx
  obtain ⟨v,read,valid,bytes,len,size⟩ := liveCell e s.cells owns good.2.2.2.1 id (List.mem_append_left _ member)
  change v.bytes s.cells.memory = old.value id.toNat at bytes
  have n := (borrowLen_eq valid).trans (congrArg List.length bytes)
  simp only [stackAt,guard,if_pos bound,pure,bind,Option.bind_some,hit]
  change Option.Rel _ ((pay (Charge.spanUnits e.abi (s.cells.memory.length (15+id.toNat)).toNat 8 + _) s.work).bind _) _
  rw [len,Charge.spanUnits_eq _ _ size,n]
  apply relBind (pay_eq e s _ good small)
  intro w m paid
  dsimp only [id,pos] at read
  rw [read,← paid.2]
  simp only [Option.bind_some]
  cases take with
  | false =>
    rw [← bytes]
    simpa only [Bool.false_eq_true,↓reduceIte] using
      writeBorrow_eq e {s with work := w} dst v paid.1 valid
  | true =>
    let cut' := cut s.cells pos
    let out := CellRelease.call cut' id
    have rel := cut_eq e s.cells i owns bound
    let t := {s with cells := out,work := w}
    have stable : Valid e t max budget := ⟨good.1,good.2.1,rel.1,CellRelease.resident (q := cut') good.2.2.2.1 _,
      paid.1.2.2.2.2.1,good.2.2.2.2.2⟩
    have same := (rel.2 {base with work := w.remaining.toNat}).trans
      (Store.takeAt_view owns i bound {base with work := w.remaining.toNat})
    have value : v.bytes out.memory = old.value id.toNat := (CellRelease.bytes_eq cut' id v).trans bytes
    have law := writeBorrow_eq e t dst v stable (valid_span cut' id v valid)
    change Option.Rel _ _ (((Dest.observe e.d e.layout out).view {base with work := w.remaining.toNat}).write dst (v.bytes out.memory)) at law
    rw [same,value] at law
    exact law

def indexed (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (take : Bool) :=
  withOperand e.fetch e s ord fun v next => do
    let word ← Number.decode (v.bytes next.cells.memory)
    guard (word.toNat < next.cells.mainCount.toNat)
    stackAt e next word.toNat take dst

theorem indexed_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (f : ExecFrame) (pc dst : Nat)
    (take : Bool) (sel : UInt8) (tail : Bytes) {max budget : Nat}
    (good : Valid e s max budget) (small : budget < 2^32) (wire : s.code.unread e.program = sel :: tail)
    (ordinal : ord.map UInt8.toNat = f.ordinals.head?) :
    Option.Rel (Post e tail max budget) (indexed e s ord dst take)
      (policy e.ctx f pc dst [if take then 0x18 else 0x17,sel] (view e s)) := by
  rw [CPolicyStack.peek_take_policy,← ordinal]
  apply withOperand_eq e.fetch e s ord e.sized good wire
  intro r v raw suffix valid _ bytes _
  simp only [bytes,Number.decode_eq,CPolicyWord.decode_eq,bind]
  cases dec : CPolicyWord.decodeBits raw with
  | none => exact .none
  | some w =>
    have count := Dest.depth_le e.d e.layout s.cells _ valid.2.2.1.choose_spec
    have size : (view e s).stack.length = s.cells.mainCount.toNat := by
      simp [view,BaseExec.machine,Store.view,Store.mainIds,Dest.observe]
    by_cases bound : w.toNat < s.cells.mainCount.toNat
    · have sign : CPolicyArithmetic.signed w = (w.toNat : Int) := if_pos (by omega)
      simp only [Option.map_some,Option.bind_some,sign,Int.natCast_nonneg,Int.toNat_natCast,
        bound,guard,if_true,pure]
      have same : view e {s with code := r} = view e s := rfl
      simpa only [suffix,same,bind] using stackAt_eq e {s with code := r} dst w.toNat take valid small bound
    · by_cases low : w.toNat < 2^63
      · have sign : CPolicyArithmetic.signed w = (w.toNat : Int) := if_pos low
        have miss := List.getElem?_eq_none (l := (view e s).stack) (i := w.toNat) (by omega)
        simp [sign,guard,bound,failure,miss]
      · have neg : ¬0 ≤ CPolicyArithmetic.signed w := by
          rw [CPolicyArithmetic.signed,if_neg low]; have := w.toNat_lt; omega
        simp [guard,bound,failure,neg]

theorem indexed_span (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (take : Bool) :
    KeepsSpan s (indexed e s ord dst take) := by
  apply keepsOperand
  intro v t
  apply keepBind
  intro w
  apply keepBind
  intro _
  unfold stackAt
  apply keepBind
  intro _
  apply keepBind
  intro paid
  apply keepBind
  intro x
  exact keepsWrite _ _ _ _

end RegScript.CSource.PolicyStack
