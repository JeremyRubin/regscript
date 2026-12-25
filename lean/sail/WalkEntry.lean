import WalkDispatch
import Link.Spills

/-! Read the active range in walk_step and consume its first byte.
Keep the pointer and position relative to this range. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def base (v : Registers) := v 2-80

def saved (v : Registers) (m : RAM) :=
  applyStores (Spill.saves v (base v) slots) m

def opened (v : Registers) (len pos : Nat) :=
  put (put (put (put v 2 (base v)) 17 len) 16 pos) 18 (v 10)

def splitHeader (op : Alu) (w : Registers) (p next addr b d : Nat) :=
  let t := put (put (put w 5 p) 6 next) 10 addr
  let t := put (put t 15 b) 7 d
  put (put t 14 (op.right b 4)) 8 (op.mask b 15)

structure Entry (code : List Insn) (start : Nat) : Prop where
  push : ∀ op v, runSegment code op 10 start v =
    let sp := op.plus (v 2) (2^64-80)
    Spill.save op v sp (.read 8 (op.plus (v 12) 8) fun len =>
      .read 8 (op.plus (v 12) 16) fun pos =>
        let t := put (put (put (put v 2 sp) 17 len) 16 pos) 18 (op.plus (v 10) 0)
        if pos ≠ len then .tail (address (start+43)) t else .tail (address (start+10)) t) slots
  read : ∀ op w, runSegment code op 9 (start+43) w =
    .read 8 (op.plus (w 12) 0) fun p =>
      let next := op.plus (w 16) 1
      let addr := op.plus p (w 16)
      .write 8 (op.plus (w 12) 16) next <|
      .read 1 (op.plus addr 0) fun b =>
      .read 8 (op.plus (w 18) 352) fun d =>
        let t := splitHeader op w p next addr b d
        if d = 0 then .tail (address (start+99)) t else .tail (address (start+52)) t
  scan : ∀ w, runSegment code rv 1 (start+52) w =
    if w 11 ≠ 0 then .tail (address (start+63)) w else .tail (address (start+53)) w

structure Caller (domain : Nat → Prop) (v : Registers) (pc p len : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 256 ≤ v 2
  stack : Mapped domain 256 (v 2-256)
  header : Mapped domain 24 (v 12)
  program : Mapped domain len p
  reader : v 12+24 ≤ v 2-256 ∨ v 2 ≤ v 12
  bytes : p+len ≤ v 2-256 ∨ v 2 ≤ p

variable {domain : Nat → Prop} {v w : Registers} {pc p len pos d : Nat}
  {m : RAM} {text : List Nat} {s : Cpu} {start : Nat} {b : UInt8} {bs : List UInt8}

theorem spills : ∀ x ∈ slots, 40 ≤ x.2 ∧ x.2+8 ≤ 80 := by decide +kernel

theorem Caller.top (h : Caller domain v pc p len) : base v+80 = v 2 :=
  Nat.sub_add_cancel (by have := h.room; omega)

theorem Caller.keep (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m bs) :
    OperandReader (v 12) p len (saved v m) bs := by
  refine input.keep fun i region => Spill.untouched_byte _ _ _ _ ?_
  intro x mem
  have := spills x mem
  have := h.top
  have := h.reader
  have := h.bytes
  omega

theorem Entry.inspect (code : Entry (loadLinked text 0) start) (image : Link.Image text)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m bs) :
    Link.AtPC text domain s 10 (if len-bs.length ≠ len then start+43 else start+10)
      (opened v len (len-bs.length)) (saved v m) := by
  have r := h.keep input
  have := h.room
  have := h.fits 2
  have := r.room
  have sp : rv.plus (v 2) (2^64-80) = base v := by
    change (v 2+(2^64-80)) % 2^64 = v 2-80
    omega
  have reg : rv.plus (v 10) 0 = v 10 := Nat.mod_eq_of_lt (h.fits 10)
  apply image.segment (by decide : 0 < 10) entry ram
  rw [code.push, sp, reg, show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega)]
  apply Link.Reaches.save (size := 80) (by rw [h.top]; omega) (fun x mem => (spills x mem).2)
  refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) r.size ?_
  refine Link.Reaches.load (fun i lo hi => h.header i (by omega) (by omega)) r.pos ?_
  dsimp only
  by_cases active : len-bs.length ≠ len
  · rw [if_pos active, if_pos active]; exact Link.Reaches.tail _ _ _ _
  rw [if_neg active, if_neg active]
  exact Link.Reaches.tail _ _ _ _

theorem Entry.enter (code : Entry (loadLinked text 0) start) (image : Link.Image text)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (b::bs)) :
    Link.AtPC text domain s 10 (start+43) (opened v len (len-(b::bs).length)) (saved v m) := by
  have hit := code.inspect image entry ram h input
  have := input.remaining
  rw [if_pos (show len-(b::bs).length ≠ len by simp only [List.length_cons] at *; omega)] at hit
  exact hit

def consumed (v : Registers) (len : Nat) (b : UInt8) (bs : List UInt8) (m : RAM) :=
  OperandReader.advance (v 12) len (b::bs) 1 (saved v m)

def fetched (v : Registers) (p len d : Nat) (b : UInt8) (bs : List UInt8) :=
  let pos := len-(b::bs).length
  splitHeader rv (opened v len pos) p (pos+1) (p+pos) b.toNat d

theorem Entry.readHeader (code : Entry (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s 10 (start+43) (opened v len (len-(b::bs).length)) (saved v m))
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (b::bs))
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) :
    Link.AtPC text domain s 19 (if d = 0 then start+99 else start+52)
      (fetched v p len d b bs) (consumed v len b bs m) := by
  have r := h.keep input
  have := r.fits
  have := r.remaining
  have := r.range
  have := r.separate
  have := r.room
  let n := len-(b::bs).length
  have active : n < len := by unfold n; simp only [List.length_cons] at *; omega
  have byte : readLE (consumed v len b bs m) 1 (p+n) = b.toNat :=
    (read_disjoint _ _ _ _ _ _ (by omega)).trans r.head
  apply hit.then_segment image (k := 9) (by decide)
  rw [code.read]
  have fields : opened v len n 12 = v 12 ∧ opened v len n 16 = n ∧
      opened v len n 18 = v 10 := ⟨rfl, rfl, rfl⟩
  rw [fields.1, fields.2.1, fields.2.2,
    show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (h.fits 12),
    show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega),
    show rv.plus n 1 = n+1 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.header i lo (by omega)) r.data ?_
  dsimp only
  rw [show rv.plus p n = p+n from Nat.mod_eq_of_lt (by omega),
    show rv.plus (p+n) 0 = p+n from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load (fun i lo hi => h.program i (by omega) (by omega)) byte ?_
  refine Link.Reaches.load field pointer ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Entry.mode (code : Entry (loadLinked text 0) start) (image : Link.Image text)
    (load : Link.AtPC text domain s 19 (start+52) w m) :
    Link.AtPC text domain s 20 (if w 11 ≠ 0 then start+63 else start+53) w m := by
  have next := code.scan w
  by_cases scan : w 11 ≠ 0
  · rw [if_pos scan] at next ⊢
    exact load.then_tail image (by decide) next
  rw [if_neg scan] at next ⊢
  exact load.then_tail image (by decide) next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
