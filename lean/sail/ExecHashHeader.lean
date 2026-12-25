import ExecHashSelect
import RegScript.ReleaseHashFields

/-! Read the HASH output width and selector count. The short count
  shares the first byte with the width. A zero marker adds another read. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m a z : RAM}
  {text : List Nat} {pc fuel start byte segments ret slot p len width count : Nat}
  {b extra : UInt8} {bs tail : Bytes}

def fieldRegs (op : Alu) (w : Registers) (field : Nat) :=
  let mask := op.mask field 31
  let t := put (put w 14 field) 10 mask
  put (put t 14 (op.right field 5)) 10 (op.plus mask 1)

def extendedRegs (op : Alu) (w : Registers) (n : Nat) :=
  put (put (put w 14 n) 10 (op.plus n (2^64-8))) 11 (op.plus 0 (2^64-8))

def segmentRegs (op : Alu) (w : Registers) :=
  let u := put (put w 12 (op.plus (w 2) 168)) 13 (op.plus (w 2) 32)
  put (put u 10 (op.plus (w 9) 0)) 11 (op.plus (w 18) 0)

structure HeaderCode (code : List Insn) (start byte segments : Nat) : Prop where
  check : ∀ w, runSegment code rv 1 (start+29) w =
    if w 10 = 0 then .tail (address (start+353)) w else .tail (address (start+30)) w
  split : ∀ op w, runSegment code op 7 (start+30) w =
    .read 1 (op.plus (w 2) 168) fun field =>
      let t := fieldRegs op w field
      .write 1 (op.plus (w 2) 1192) (op.byte (t 10)) <|
      .write 1 (op.plus (w 2) 136) (op.byte (t 14)) <|
        if t 14 = 0 then .tail (address (start+224)) t else .tail (address (start+37)) t
  extend : BaseOp.ByteCall code (start+224) 136 byte
  extra : ∀ w, runSegment code rv 1 (start+228) w =
    if w 10 = 0 then .tail (address (start+353)) w else .tail (address (start+229)) w
  minimal : ∀ op w, runSegment code op 4 (start+229) w =
    .read 1 (op.plus (w 2) 136) fun n =>
      let t := extendedRegs op w n
      if t 11 ≥ t 10 then .tail (address (start+37)) t else .tail (address (start+233)) t
  setup : ∀ op w, runSegment code op 4 (start+37) w =
    .tail (address (start+41)) (segmentRegs op w)
  call : Replay.callTarget code (start+41) = some (address segments)

def HeaderWrites (v : Registers) (a m : RAM) :=
  ∀ i, (i < base v ∨ base v+1208 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

theorem HeaderWrites.trans (later : HeaderWrites v z a) (prior : HeaderWrites v a m) :
    HeaderWrites v z m := fun i area rd => (later i area rd).trans (prior i area rd)

def byteRAM (v : Registers) (slot len : Nat) (b : UInt8) (bs : Bytes) (m : RAM) :=
  operandByteRAM (v 11) (base v+slot) len (b::bs) m

theorem byteRAM.keep {i : Nat} (away : i ≠ base v+slot)
    (rd : i < v 11+16 ∨ v 11+24 ≤ i) : byteRAM v slot len b bs m i = m i := by
  unfold byteRAM operandByteRAM
  exact (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ rd)

theorem byteRAM.writes (inside : slot < 1208) :
    HeaderWrites v (byteRAM v slot len b bs m) m :=
  fun _ area rd => byteRAM.keep (by omega) rd

/-- A successful byte read writes the local slot and the reader's cursor.
    All saved registers remain available for the next helper call. -/
theorem Active.readByte (active : Active domain v w pc m)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel byte w m)
    (link : w 1 = address ret) (rd : w 10 = v 11) (dst : w 11 = base v+slot)
    (inside : slot < 1208) (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (b::bs)) :
    let a := byteRAM v slot len b bs m
    ∃ u, Active domain v u pc a ∧ u 10 = 1 ∧ readLE a 1 (base v+slot) = b.toNat ∧
      OperandReader (v 11) p len a bs ∧ Link.AtPC text domain s (fuel+12) ret u a := by
  have := active.stack.top
  have := active.stack.fits 2
  obtain ⟨_, steps, ready, ram⟩ := hit
  obtain ⟨u, kept, ok, done, more, ready'⟩ := verifier_byte leaf ready ram link
    (by rw [rd]; exact mapped) (fun _ => wire) (bs := b::bs)
    (by rw [rd]; exact input) (by omega)
  rw [rd, dst] at ready'
  exact ⟨u, active.keep kept (fun i lo hi => byteRAM.keep (by omega) (by omega)), ok,
    read_store _ _ _ _ b.toNat_lt, input.byte _ (by omega) (by omega),
    done, steps.append more, ready'⟩

private theorem fieldValues (w : Registers) (b : UInt8) :
    fieldRegs rv w b.toNat 10 = b.toNat%32+1 ∧ fieldRegs rv w b.toNat 14 = b.toNat/32 := by
  obtain ⟨mask, count⟩ := Prod.mk.inj (ReleaseHashFields.split_eq b)
  exact ⟨(Nat.mod_eq_of_lt (show (b.toNat &&& 31)+1 < 2^64 by omega)).trans mask, count⟩

private theorem fieldSaved (op : Alu) (w : Registers) (field : Nat) :
    Preserved w (fieldRegs op w field) := by
  unfold fieldRegs
  iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem HeaderCode.decode (code : HeaderCode (loadLinked text 0) start byte segments)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+29) w m)
    (active : Active domain v w pc m) (ok : w 10 = 1)
    (field : readLE m 1 (base v+168) = b.toNat)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m bs) :
    ∃ t a, Active domain v t pc a ∧ t 14 = b.toNat/32 ∧
      readLE a 1 (base v+1192) = b.toNat%32+1 ∧ OperandReader (v 11) p len a bs ∧
      HeaderWrites v a m ∧ Link.AtPC text domain s (fuel+1+7)
        (if b.toNat/32 = 0 then start+224 else start+37) t a := by
  have test := code.check w
  rw [ok, if_neg (by decide)] at test
  have entered := hit.then_tail image (by decide) test
  let t := fieldRegs rv w b.toNat
  let a := storeLE (storeLE m 1 (base v+1192) (b.toNat%32+1)) 1 (base v+136) (b.toNat/32)
  have same (i : Nat) (away : i ≠ base v+1192) (other : i ≠ base v+136) : a i = m i :=
    (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))
  have := active.stack.top
  have := active.stack.fits 2
  have := b.toNat_lt
  obtain ⟨width, count⟩ := fieldValues w b
  have small : b.toNat%32+1 < 2^8 := by omega
  refine ⟨t, a, active.keep (fieldSaved _ _ _) (fun i lo hi => same i (by omega) (by omega)),
    count, ?_, input.keep (fun i h => same i (by omega) (by omega)),
    fun i area _ => same i (by omega) (by omega), ?_⟩
  · exact (read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans
      (read_store _ _ _ _ small)
  apply entered.then_segment image (by decide)
  have addAt (j : Nat) (bound : j < 1208) : rv.plus (base v) j = base v+j :=
    Nat.mod_eq_of_lt (by omega)
  rw [code.split, active.sp, addAt 168 (by decide), addAt 1192 (by decide), addAt 136 (by decide)]
  refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) field ?_
  dsimp only
  rw [width, count, show rv.byte (b.toNat%32+1) = _ from Nat.mod_eq_of_lt small,
    show rv.byte (b.toNat/32) = b.toNat/32 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl (Link.Reaches.store rfl ?_)
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem extendedFields (op : Alu) (w : Registers) (x : Nat) :
    extendedRegs op w x 11 = op.plus 0 (2^64-8) ∧
    extendedRegs op w x 10 = op.plus x (2^64-8) := ⟨rfl, rfl⟩

private theorem extendedTest (w : Registers) (b : UInt8) :
    let t := extendedRegs rv w b.toNat
    t 11 ≥ t 10 ↔ b.toNat = 0 ∨ 7 < b.toNat := by
  have := b.toNat_lt
  obtain ⟨limit, value⟩ := extendedFields rv w b.toNat
  dsimp only
  rw [limit, value]
  simp only [rv, add]
  omega

private theorem HeaderCode.longCount (code : HeaderCode (loadLinked text 0) start byte segments)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+224) w m)
    (active : Active domain v w pc m) (saved : readLE m 1 (base v+1192) = width)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (extra::tail))
    (canonical : extra.toNat = 0 ∨ 7 < extra.toNat) :
    ∃ n u a, Active domain v u pc a ∧ u 14 = extra.toNat ∧
      readLE a 1 (base v+1192) = width ∧ OperandReader (v 11) p len a tail ∧
      HeaderWrites v a m ∧ Link.AtPC text domain s n (start+37) u a := by
  obtain ⟨n, _, caller, link, rd, dst, call⟩ := active.enterByte code.extend leaf.toImage hit (by decide)
  obtain ⟨u, current, ok, size, next, back⟩ :=
    caller.readByte leaf call link rd dst (by decide) above separate mapped wire input
  have test := code.extra u
  rw [ok, if_neg (by decide)] at test
  have checked := back.then_tail leaf.toImage (by decide) test
  have := active.stack.top
  have := active.stack.fits 2
  let t := extendedRegs rv u extra.toNat
  let a := byteRAM v 136 len extra tail m
  have live : Active domain v t pc a := by
    unfold t extendedRegs
    iterate 3 refine Active.put ?_ _ _ (by decide)
    exact current
  have step : Link.AtPC text domain s (n+12+1+4) (start+37) t a := by
    apply checked.then_segment leaf.toImage (by decide)
    rw [code.minimal, current.sp, show rv.plus (base v) 136 = base v+136 from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => current.stack.mapped i (by omega) (by omega)) size ?_
    dsimp only
    rw [if_pos ((extendedTest u extra).mpr canonical)]
    exact Link.Reaches.tail _ _ _ _
  exact ⟨_, t, a, live, rfl, (read_same _ _ (fun i lo hi =>
    byteRAM.keep (by omega) (by omega))).trans saved, next, byteRAM.writes (by decide), step⟩

private theorem HeaderCode.fields (code : HeaderCode (loadLinked text 0) start byte segments)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel byte w m)
    (active : Active domain v w pc m) (link : w 1 = address (start+29))
    (rd : w 10 = v 11) (dst : w 11 = base v+168)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m bs)
    (fields : ReleaseHashFields.read ReleaseHashFields.byte bs = some ((width,count),tail)) :
    ∃ n u a, Active domain v u pc a ∧ u 14 = count ∧ readLE a 1 (base v+1192) = width ∧
      OperandReader (v 11) p len a tail ∧ HeaderWrites v a m ∧
      Link.AtPC text domain s n (start+37) u a := by
  cases bs with
  | nil => contradiction
  | cons b rest =>
    obtain ⟨_, current, ok, field, unread, back⟩ :=
      active.readByte leaf hit link rd dst (by decide) above separate mapped wire input
    obtain ⟨t, z, live, amount, saved, next, changes, step⟩ :=
      code.decode (b := b) leaf.toImage back current ok field above separate unread
    have writes : HeaderWrites v z m := changes.trans (byteRAM.writes (by decide))
    by_cases short : 32 ≤ b.toNat
    · rw [ReleaseHashFields.inline b rest short] at fields
      cases fields
      rw [if_neg (by omega)] at step
      exact ⟨_, t, z, live, amount, saved, next, writes, step⟩
    have long := Nat.lt_of_not_ge short
    have zero := Nat.div_eq_of_lt long
    rw [if_pos zero] at step
    rw [Nat.mod_eq_of_lt long] at saved
    cases rest with
    | nil =>
      have eq := (Prod.mk.inj (ReleaseHashFields.split_eq b)).2
      simp [ReleaseHashFields.read, bind, StateT.bind, ReleaseHashFields.byte, eq, zero] at fields
    | cons extra rest =>
      rw [ReleaseHashFields.extended b extra rest long] at fields
      split at fields <;> try contradiction
      rename_i canonical
      cases fields
      obtain ⟨_, u, a, final, countEq, widthEq, reader, last, done⟩ :=
        code.longCount leaf step live saved above separate mapped wire next canonical
      exact ⟨_, u, a, final, countEq, widthEq, reader, last.trans writes, done⟩

theorem HeaderCode.enter (code : HeaderCode (loadLinked text 0) start byte segments)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel byte w m)
    (active : Active domain v w pc m) (link : w 1 = address (start+29))
    (rd : w 10 = v 11) (dst : w 11 = base v+168)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m bs)
    (fields : ReleaseHashFields.read ReleaseHashFields.byte bs = some ((width,count),tail)) :
    ∃ n u a, Active domain v u pc a ∧ u 1 = address (start+43) ∧ u 10 = v 10 ∧
      u 11 = v 11 ∧ u 12 = base v+168 ∧ u 13 = base v+32 ∧ u 14 = count ∧
      readLE a 1 (base v+1192) = width ∧ OperandReader (v 11) p len a tail ∧
      HeaderWrites v a m ∧ Link.AtPC text domain s n segments u a := by
  obtain ⟨_, t, a, current, size, saved, next, changes, ready⟩ :=
    code.fields leaf hit active link rd dst above separate mapped wire input fields
  have setup := ready.then_tail leaf.toImage (by decide) (code.setup rv t)
  have call := setup.then_tail leaf.toImage (by decide) (Replay.direct_call code.call _)
  have := current.stack.top
  have := current.stack.fits 2
  have machine : rv.plus (t 9) 0 = v 10 := by
    rw [current.machine]
    exact Nat.mod_eq_of_lt (current.stack.fits 10)
  have reader : rv.plus (t 18) 0 = v 11 := by
    rw [current.reader]
    exact Nat.mod_eq_of_lt (current.stack.fits 11)
  have ptr (offset : Nat) (inside : offset < 1208) : rv.plus (t 2) offset = base v+offset := by
    rw [current.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, put (segmentRegs rv t) 1 (address (start+43)), a, ?_, rfl,
    machine, reader, ptr 168 (by decide), ptr 32 (by decide),
    size, saved, next, changes, call⟩
  unfold segmentRegs
  iterate 5 refine Active.put ?_ _ _ (by decide)
  exact current

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
