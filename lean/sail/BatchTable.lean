import BatchNext
import BatchReject

/-! A scan uses a fixed directory. Its byte fields and the definition
order calculation survive all argument scratch and cursor writes. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId ReleaseBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Table (domain : Nat → Prop) (v : Registers) (d p table : Nat)
    (m : RAM) (arities : Bytes) (marks : Nat → Bool) : Prop where
  count : Count domain v d arities.length m
  lookup : ∀ (id n : UInt8), arities[id.toNat]? = some n →
    Arity domain v m d table id n ∧ Definition domain v m (table + 32 * id.toNat) ∧
    marker v m (table + 32 * id.toNat) p = marks id.toNat

structure ScanCode (text : List Nat) (l : Site) (reader take : Nat) : Prop where
  byte : Link.Leaf text l.reader rsByteBytes
  scan : Scan (loadLinked text 0) l
  args : ArgumentCode text l reader take
  order : Order (loadLinked text 0) l

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v : Registers} {pc d p len table fuel take reader cursors : Nat}
  {m a : RAM} {bs rest arities : Bytes} {marks : Nat → Bool}
  {id n : UInt8} {call : ReleaseBatch.Call}

theorem Table.keep (dir : Table domain v d p table m arities marks)
    (same : ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) :
    Table domain v d p table a arities marks := by
  refine ⟨dir.count.keep same, ?_⟩
  intro id n valid
  obtain ⟨fields, order, mark⟩ := dir.lookup id n valid
  obtain ⟨after, eq⟩ := order.keep p same
  exact ⟨⟨fields.pointer, (fields.pointer.read same).trans fields.tablePtr, fields.field,
    (fields.field.read same).trans fields.value⟩, after, eq.trans mark⟩

private theorem arg_count {k : Nat} {args : List Arg}
    (valid : readArgs cursors k bs = some (args, rest)) : args.length = k := by
  induction k generalizing bs args with
  | zero => cases valid; rfl
  | succ k ih =>
    simp only [readArgs, bind, Option.bind_eq_some_iff, Prod.exists] at valid
    obtain ⟨arg, tail, _, args, after, others, last⟩ := valid
    cases last
    exact congrArg Nat.succ (ih others)

private theorem unpack
    (valid : record arities cursors (id :: bs) = some (call, rest)) :
    ∃ n, arities[id.toNat]? = some n ∧ call.id = id.toNat ∧
      readArgs cursors n.toNat bs = some (call.arguments, rest) ∧
      call.arguments.length = n.toNat := by
  simp only [record, bind, Option.bind_eq_some_iff, Prod.exists] at valid
  obtain ⟨n, selected, args, after, parsed, last⟩ := valid
  cases last
  exact ⟨n, selected, rfl, parsed, arg_count parsed⟩

theorem ScanCode.arguments (code : ScanCode text l reader take)
    (scan : v 13 = 1) (fields : Arity domain v m d table id n)
    (next : Next text domain s l v pc d fuel m (.routine id)) :
    Arguments text domain s l v pc d (fuel+33) m (table + 32 * id.toNat) n := by
  obtain ⟨w, state, chosen, start⟩ := next
  obtain ⟨t, ctx, ptr, indexed⟩ := code.scan.lookup code.byte.toImage start chosen state
    fields.pointer fields.tablePtr (by have := fields.field.fits; omega)
  obtain ⟨free, skip, _⟩ := ctx.scanning scan
  rw [if_pos free] at indexed
  have bypass : runSegment (loadLinked text 0) rv 1 (l.start+29) t =
      .tail (address (l.start+34)) t := by rw [code.scan.bypass, if_pos skip]
  exact code.scan.readArity code.byte.toImage
    (indexed.then_tail code.byte.toImage (by decide) bypass) ctx ptr fields.field fields.value

theorem ScanCode.inspect (code : ScanCode text l reader take)
    (scan : v 13 = 1) (stack : Mapped domain 176 (base v))
    (dir : Table domain v d p table m arities marks)
    (next : Next text domain s l v pc d fuel m (.routine id))
    (input : Operands domain v d p len m bs)
    (valid : record arities cursors (id :: bs) = some (call, rest))
    (bindings : Bindings domain v d cursors m) :
    ∃ b, Scanned text domain s l v pc d (fuel+(45+151*call.arguments.length)) b (marks call.id) ∧
      Operands domain v d p len b rest ∧ Outside v b m := by
  obtain ⟨n, selected, ident, parsed, length⟩ := unpack valid
  obtain ⟨fields, order, eq⟩ := dir.lookup id n selected
  have args := code.arguments scan fields next
  obtain ⟨r, b, live, whereAt, suffix, hit, same⟩ :=
    args.scan code.args input stack scan bindings fields.field fields.value parsed
  obtain ⟨check, mark⟩ := order.keep p same
  obtain ⟨u, active, status, more, branch⟩ :=
    code.order.check code.byte.toImage hit live whereAt scan suffix check
  have result := code.order.route code.byte.toImage code.args.ids code.args.pop branch active
    stack status more
  rw [mark, eq] at result
  rw [ident, length, show fuel+(45+151*n.toNat) = fuel+33+4+151*n.toNat+8 by omega]
  exact ⟨b, result, suffix, same⟩

theorem ScanCode.visit (code : ScanCode text l reader take)
    (batch : v 12 = 0x5d) (scan : v 13 = 1) (stack : Mapped domain 176 (base v))
    (dir : Table domain v d p table m arities marks)
    (next : Next text domain s l v pc d fuel m (.routine id))
    (input : Operands domain v d p len m bs)
    (valid : record arities cursors (id :: bs) = some (call, rest))
    (bindings : Bindings domain v d cursors m) (earlier : marks call.id = false) :
    ∃ u b, Active domain v pc d u b ∧ u 20 &&& 1 = 1 ∧
      Link.AtPC text domain s (fuel+(48+151*call.arguments.length)) l.start u b ∧
      Operands domain v d p len b rest ∧
      ∀ i, (i < base v ∨ v 2 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → b i = m i := by
  obtain ⟨b, result, suffix, same⟩ := code.inspect scan stack dir next input valid bindings
  rw [earlier, Scanned, if_pos ⟨batch, rfl⟩] at result
  obtain ⟨z, done, flag, resume⟩ := result
  refine ⟨z, b, done, flag, ?_, suffix, same⟩
  rw [show fuel+(48+151*call.arguments.length) = fuel+(45+151*call.arguments.length)+3 by omega]
  exact resume

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
