import RegScript.CSourcePolicyRead
import RegScript.CSourcePolicyExecCursor

namespace RegScript.CSource.PolicyExec.Literal
open VM MixedExec Wire

theorem compact_suffix {args v : Bytes} {n : Nat} (parse : readCompact args = some (n,v)) :
    args.drop (compactWidth n) = v := by
  cases args with
  | nil => contradiction
  | cons tag tail =>
    obtain ⟨w,rest⟩ := CPolicyFrame.prefix_width tag tail v n parse
    rw [w, Nat.add_comm 1]
    exact rest.symm

theorem compact_append {args v : Bytes} {n : Nat} (parse : readCompact args = some (n,v))
    (tail : Bytes) : readCompact (args ++ tail) = some (n,v ++ tail) := by
  cases args with
  | nil => contradiction
  | cons tag field =>
    have room := PolicyRead.compact_room parse
    obtain ⟨width, _⟩ := CPolicyFrame.prefix_width tag field v n parse
    rw [width] at room
    have fits : (CPolicyFrame.fieldWidth tag).toNat ≤ field.length := by simp at room; omega
    rw [CPolicyFrame.compact_eq] at parse
    change readCompact (tag :: (field ++ tail)) = _
    rw [CPolicyFrame.compact_eq]
    simp [CPolicyFrame.parseCompact, fits, guard, List.take_append_of_le_length fits,
      List.drop_append_of_le_length fits, show (CPolicyFrame.fieldWidth tag).toNat ≤ field.length + tail.length by omega,
      failure, Alternative.failure] at parse ⊢
    split at parse <;> simp_all
    all_goals split at parse <;> simp_all

/-- Take the C span and pass its pointer and length verbatim to the
destination, including a null data pointer on zero-length input. -/
private def copy (e : Env σ) (mem : Bytes) (r : Reader) (n dst : Nat)
    (state : Reader → State σ) : Option (State σ) := do
  let (ok, next, span) := Reader.take n r (some ⟨none,0⟩)
  guard ok
  let v ← span
  let t := state next
  let cells ← BorrowedWrite.writeSpan e.p e.layout t.cells dst mem v
  return {t with cells}

private theorem take_live {r : Reader} {bs : Bytes} {cap n : Nat}
    (h : r.Live bs cap) (fits : n ≤ r.len - r.pos) :
    BorrowedWrite.Live bs ⟨r.data.map (· + r.pos), n⟩ := by
  have hb := h.backing
  have hc := h.cursor
  cases ptr : r.data with
  | none =>
    have hz := h.nullEmpty ptr
    simpa [ptr, BorrowedWrite.Live] using (show n = 0 by omega)
  | some p =>
    simp only [ptr, Option.getD_some] at hb
    simpa [ptr, BorrowedWrite.Live] using (show p + r.pos + n ≤ bs.length by omega)

private theorem copy_eq (e : Env σ) (mem : Bytes) (r : Reader) (n dst : Nat)
    (state : Reader → State σ) {max budget : Nat} (live : r.Live mem max)
    (fits : n ≤ (r.unread mem).length) (good : Valid e (state (r.skip n)) max budget) :
    let t := state (r.skip n)
    Option.Rel (Post e (t.code.unread e.program) max budget) (copy e mem r n dst state)
      ((view e t).write dst ((r.unread mem).take n)) := by
  let t := state (r.skip n)
  have room := Reader.unread_length live
  rw [room] at fits
  let v : CSource.Span := ⟨r.data.map (· + r.pos), n⟩
  have input : BorrowedWrite.Live mem v := take_live live fits
  obtain ⟨rc, rs, ⟨free, owns⟩, resident, balance, agrees⟩ := good
  let base := {t.base with stream := t.stream.unread e.witness, work := t.work.remaining.toNat, site := t.cache.site.toNat}
  have ref := BorrowedWrite.writeSpan_eq e.p e.d e.layout t.cells free owns resident base dst mem v input
  have bytes : BorrowedWrite.contents mem v = (r.unread mem).take n := Reader.borrowed_bytes live fits
  rw [bytes] at ref
  change Option.Rel _ _ ((view e t).write dst _)
  change _ = (view e t).write dst _ at ref
  rw [← ref]
  simp only [copy, Reader.take_eq, fits, ↓reduceIte, Option.map_some, guard, pure, bind, Option.bind_some]
  change Option.Rel _ ((BorrowedWrite.writeSpan e.p e.layout t.cells dst mem v).bind _) _
  cases out : BorrowedWrite.writeSpan e.p e.layout t.cells dst mem v with
  | none => exact .none
  | some cells =>
    obtain ⟨owned, res⟩ := BorrowedWrite.preserves owns resident input out
    exact .some ⟨rfl, ⟨rc, rs, ⟨_, owned⟩, res, balance, agrees⟩, rfl⟩

private theorem copy_short (e : Env σ) (mem : Bytes) (r : Reader) (n dst : Nat)
    (state : Reader → State σ) {max : Nat} (live : r.Live mem max)
    (short : ¬ n ≤ (r.unread mem).length) : copy e mem r n dst state = none := by
  rw [Reader.unread_length live] at short
  simp [copy, Reader.take_eq, short, guard, failure, Alternative.failure]

def call (e : Env σ) (s : State σ) (dst : Nat) (literal : Bool) :=
  let memory := if literal then e.program else e.witness
  let input := if literal then s.code else s.stream
  do
    let (n, r) ← PolicyRead.compact? memory input
    guard (n ≤ 520)
    let w ← pay (Charge.spanUnits e.abi n 8) s.work
    copy e memory r n dst fun next =>
      if literal then {s with work := w, code := next} else {s with work := w, stream := next}

theorem byteSpan {mem : Bytes} {r code : Reader} {v : UInt8}
    (read : r.byte? mem = some (v,code)) : code.toSpan = r.toSpan := by
  have eq : code = r.skip 1 := by
    unfold Reader.byte? Reader.load at read
    split at read
    · change none = some (v,code) at read; contradiction
    · simp_all +zetaDelta [Option.bind_eq_bind, Option.bind_eq_some_iff]
      grind
  rw [eq]; rfl

theorem payloadSpan {n : Nat} {mem bs : Bytes} {r code : Reader}
    (h : PolicyRead.payload r mem n = some (bs,code)) : code.toSpan = r.toSpan := by
  by_cases fit : n ≤ r.len - r.pos
  · simp [PolicyRead.payload, Reader.take_eq, fit, guard] at h
    rw [← h.2]; rfl
  · simp [PolicyRead.payload, Reader.take_eq, fit, guard, failure, Alternative.failure] at h

theorem compactSpan {mem : Bytes} {r next : Reader} {n : Nat}
    (h : PolicyRead.compact? mem r = some (n,next)) : next.toSpan = r.toSpan := by
  unfold PolicyRead.compact? at h
  simp only [bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨tag, after, read, result⟩ := h
  have same := byteSpan read
  split at result
  · cases result; exact same
  · simp only [Option.bind_eq_some_iff, Prod.exists] at result
    obtain ⟨bs, mid, fetched, _, _, pair⟩ := result
    cases pair
    exact (payloadSpan fetched).trans same

theorem keeps (e : Env σ) (s : State σ) (dst : Nat) (literal : Bool) :
    KeepsSpan s (call e s dst literal) := by
  intro t h
  unfold call at h
  simp only [bind, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨n,r,parsed, _, _, w, _, c⟩ := h
  by_cases fit : n ≤ r.len - r.pos
  · simp [copy, Reader.take_eq, fit, guard, Option.bind_eq_some_iff] at c
    obtain ⟨cells, _, rfl⟩ := c
    cases literal
    · rfl
    · change r.toSpan = s.code.toSpan
      exact compactSpan (mem := e.program) parsed
  · simp [copy, Reader.take_eq, fit, guard, failure, Alternative.failure] at c

private theorem readPrefix {r : Reader} {mem bytes : Bytes} {max n : Nat}
    (live : r.Live mem max) (parse : readCompact (r.unread mem) = some (n,bytes)) :
    (r.skip (compactWidth n)).Live mem max ∧ (r.skip (compactWidth n)).unread mem = bytes := by
  have room := PolicyRead.compact_room parse
  rw [Reader.unread_length live] at room
  exact ⟨Reader.skip_live live room, (Reader.unread_skip ..).trans (compact_suffix parse)⟩

theorem const_eq (e : Env σ) (s : State σ) (dst : Nat) (args v tail : Bytes) (n : Nat)
    (frame : ExecFrame) (offset : Nat) {max budget : Nat} (good : Valid e s max budget)
    (small : budget < 2^32) (parse : readCompact args = some (n,v)) (len : v.length = n)
    (wire : s.code.unread e.program = args ++ tail) :
    Option.Rel (Post e tail max budget) (call e s dst true)
      (policy e.ctx frame offset dst (0 :: args) (view e s)) := by
  have parsed : readCompact (s.code.unread e.program) = some (n,v ++ tail) := wire ▸ compact_append parse tail
  obtain ⟨fresh, suffix⟩ := readPrefix good.1 parsed
  let r := s.code.skip (compactWidth n)
  change r.unread e.program = v ++ tail at suffix
  have fits : n ≤ (r.unread e.program).length := by simp [suffix, len]
  have bytes : (r.unread e.program).take n = v := by rw [suffix, ← len]; simp
  have remaining : (r.skip n).unread e.program = tail := by rw [Reader.unread_skip, suffix, ← len]; simp
  change Option.Rel _ _ ((readCompact args).bind fun (n,bs) => do
    guard (bs.length == n && n ≤ 520)
    (← (view e s).debit (units bs.length)).write dst bs)
  by_cases bound : n ≤ 520
  · simp only [call, ↓reduceIte, PolicyRead.compact_step good.1, parsed, parse, Option.map_some, bind,
      guard, bound, len, beq_self_eq_true, Bool.true_and, decide_true, pure, Option.bind_some,
      Charge.spanUnits_eq e.abi n bound]
    apply relBind (pay_eq e s _ good small)
    intro w vm paid
    have codeLive := Reader.skip_live fresh ((Reader.unread_length fresh) ▸ fits)
    have valid : Valid e {s with work := w, code := r.skip n} max budget :=
      ⟨codeLive, paid.1.2⟩
    have eq := copy_eq e e.program r n dst (fun next => {s with work := w, code := next}) fresh fits valid
    simpa only [remaining, bytes, ← paid.2, view, BaseExec.machine] using eq
  · simp [call, PolicyRead.compact_step good.1, parsed, parse, bound, len, guard, failure,
      Alternative.failure]

theorem arg_eq (e : Env σ) (s : State σ) (dst : Nat) (frame : ExecFrame) (offset : Nat)
    {max budget : Nat} (good : Valid e s max budget) (small : budget < 2^32) :
    Option.Rel (Post e (s.code.unread e.program) max budget) (call e s dst false)
      (policy e.ctx frame offset dst [1] (view e s)) := by
  have read := PolicyRead.compact_step good.2.1
  change Option.Rel _ _ ((readCompact (s.stream.unread e.witness)).bind fun (n,stream) => do
    guard (n ≤ 520)
    let (v, vm) ← ({view e s with stream}).read n
    (← vm.debit (units n)).write dst v)
  unfold call
  simp only [Bool.false_eq_true, ↓reduceIte, read]
  cases parsed : readCompact (s.stream.unread e.witness) with
  | none => exact .none
  | some pair =>
    rcases pair with ⟨n,bs⟩
    by_cases bound : n ≤ 520
    · obtain ⟨fresh, suffix⟩ := readPrefix good.2.1 parsed
      let r := s.stream.skip (compactWidth n)
      change r.unread e.witness = bs at suffix
      by_cases available : n ≤ bs.length
      · have fits : n ≤ (r.unread e.witness).length := suffix ▸ available
        have room := fits
        rw [Reader.unread_length fresh] at room
        have endStream : (r.skip n).unread e.witness = bs.drop n := by rw [Reader.unread_skip, suffix]
        simp only [Option.map_some, bind, Option.bind_some, guard, bound, ↓reduceIte, pure,
          Machine.read, available, and_self, Charge.spanUnits_eq e.abi n bound]
        let initial := {s with stream := r.skip n}
        have valid : Valid e initial max budget := ⟨good.1, Reader.skip_live fresh room, good.2.2⟩
        have same : view e initial = {view e s with stream := bs.drop n} := by
          simp [initial, view, BaseExec.machine, Native.Store.view, endStream]
        rw [← same]
        apply relBind (pay_eq e initial (units n) valid small)
        intro w vm paid
        have eq := copy_eq e e.witness r n dst (fun next => {s with work := w, stream := next}) fresh fits paid.1
        simpa only [suffix, ← paid.2, initial, view, BaseExec.machine] using eq
      · have short : ¬ n ≤ (r.unread e.witness).length := by rwa [suffix]
        simp only [Option.map_some, bind, Option.bind_some, guard, bound, ↓reduceIte, pure,
          Machine.read, available, and_false, Option.bind_none]
        cases pay (Charge.spanUnits e.abi n 8) s.work with
        | none => exact .none
        | some w =>
          rw [Option.bind_some, copy_short e e.witness r n dst _ fresh short]
          exact .none
    · simp [bound, guard, failure, Alternative.failure]

end RegScript.CSource.PolicyExec.Literal
