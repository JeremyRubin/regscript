import RegScript.CSourcePolicyStackRelease

namespace RegScript.CSource.PolicyStack
open VM Native CellWrite MixedExec PolicyExec

private def popBody (regs : String) := String.intercalate "\n" [
  "_Bool rs_alt_pop(Machine *m, RsSpan *out) {",
  "    if (!m->alt_count)", "        return 0;",
  "    uint16_t id = m->w->order[RS_STACK_LIMIT - m->alt_count--];",
  "    if (!read_cell(m, " ++ regs ++ " + id, out))", "        return 0;",
  "    release_cell(m, id);", "    return 1;", "}"]

private def registers : {n : Nat // (cMemoryFunction! "rs_alt_pop") = popBody "RS_REGISTERS" ∧
    n = (cEnumValue! "RS_REGISTERS")} := ⟨15,by decide +kernel⟩

def pop (e : Env σ) (s : State σ) : Option (Operand.Borrow × Dest.State σ) := do
  let q := s.cells
  guard (0 < q.altCount.toNat)
  let id := q.order ((cEnumValue! "RS_STACK_LIMIT") - q.altCount.toNat)
  let cut := {q with altCount := q.altCount - 1}
  let v ← Operand.readCell e.fetch e.layout cut.memory (registers.val + id.toNat)
  return (v, CellRelease.call cut id)

private theorem pop_eq (e : Env σ) (s : State σ) {max budget : Nat} (good : Valid e s max budget)
    (present : 0 < s.cells.altCount.toNat) :
    ∃ v q, pop e s = some (v,q) ∧ Valid e {s with cells := q} max budget ∧ v.valid q.memory ∧
      borrowLen v ≤ 520 ∧ (view e s).alt = v.bytes q.memory :: (view e {s with cells := q}).alt ∧
      view e {s with cells := q} = {view e s with alt := (view e s).alt.tail} := by
  obtain ⟨rc,rs,⟨free,owns⟩,res,bal,cache⟩ := good
  let old := Dest.observe e.d e.layout s.cells
  let id := s.cells.order (1000 - s.cells.altCount.toNat)
  let cut := {s.cells with altCount := s.cells.altCount - 1}
  let out := CellRelease.call cut id
  have ids := Store.alt_pop_ids owns present
  have mem : id.toNat ∈ old.altIds := by rw [show old.altIds = _ from ids]; exact .head _
  obtain ⟨v,read,valid,bytes,_,short⟩ := liveCell e s.cells owns res id (List.mem_append_right _ mem)
  have h := release_eq e cut id old.popAlt (Store.popAlt_valid owns present) rfl rfl (by
    change (List.range' (1000-(s.cells.altCount-1).toNat) (s.cells.altCount-1).toNat).map _ = _
    rw [decCount _ present]; rfl) rfl rfl
  have parts := Store.popAlt_view owns present
    ({s.base with stream := s.stream.unread e.witness, work := s.work.remaining.toNat, site := s.cache.site.toNat} : Machine)
  have post := h.2 ({s.base with stream := s.stream.unread e.witness, work := s.work.remaining.toNat, site := s.cache.site.toNat} : Machine)
  change view e {s with cells := out} = _ at post
  have keep : v.bytes out.memory = old.value old.altId := (CellRelease.bytes_eq cut id v).trans bytes
  refine ⟨v,out,?_,⟨rc,rs,⟨_,h.1⟩,CellRelease.resident (q := cut) res _,bal,cache⟩,
    valid_span cut id v valid,short,?_,post.trans parts.2⟩
  · simp [pop,registers,present,guard, show Operand.readCell e.fetch e.layout s.cells.memory (15+id.toNat) = some v from read,
      id,cut,out] at *
  · rw [keep,post]; exact parts.1

def fromAlt (e : Env σ) (s : State σ) (dst : Nat) : Option (State σ) := do
  let (v,cells) ← pop e s
  let w ← pay (Charge.spanUnits e.abi (borrowLen v) 8) s.work
  writeBorrow e {s with cells,work := w} dst v

private theorem debitAlt (m : Machine) (rest : List Bytes) (cost dst : Nat) (v : Bytes) :
    ((m.debit cost).bind fun paid => ({paid with alt := rest} : Machine).write dst v) =
      (({m with alt := rest} : Machine).debit cost).bind (fun paid => paid.write dst v) := by
  unfold Machine.debit
  split <;> rfl

theorem fromAlt_eq (e : Env σ) (s : State σ) (f : ExecFrame) (pc dst : Nat)
    (tail : Bytes) {max budget : Nat} (good : Valid e s max budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = tail) :
    Option.Rel (Post e tail max budget) (fromAlt e s dst) (policy e.ctx f pc dst [0x1a] (view e s)) := by
  rw [CPolicyStack.fromalt_policy]
  by_cases present : 0 < s.cells.altCount.toNat
  · obtain ⟨v,q,ran,valid,input,short,items,after⟩ := pop_eq e s good present
    simp only [fromAlt,ran,bind,Option.bind_some,items,Charge.spanUnits_eq _ _ short]
    rw [debitAlt]
    have eq : {view e s with alt := (view e {s with cells := q}).alt} = view e {s with cells := q} := by
      rw [items,List.tail_cons] at after
      exact after.symm
    rw [eq,← borrowLen_eq input]
    apply relBind (pay_eq e {s with cells := q} (units (borrowLen v)) valid small)
    intro w vm paid
    rw [← paid.2]
    simpa only [← wire] using writeBorrow_eq e {s with cells := q,work := w} dst v paid.1 input
  · have zero : s.cells.altCount.toNat = 0 := by omega
    have empty : (view e s).alt = [] := by simp [view,BaseExec.machine,Store.view,Store.altIds,Dest.observe,zero]
    simp [empty,fromAlt,pop,present,guard,failure]

theorem fromAlt_span (e : Env σ) (s : State σ) (dst : Nat) : KeepsSpan s (fromAlt e s dst) := by
  apply keepBind
  rintro ⟨v,q⟩
  apply keepBind
  intro w
  exact keepsWrite e {s with cells := q,work := w} dst v

end RegScript.CSource.PolicyStack
