import WalkDispatch
import Link.Spills

/-! Read the active range in rs_walk_step and consume its first byte.
Keep the pointer and position relative to this range. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def base (v : Registers) := v 2-112

def saved (v : Registers) (m : RAM) :=
  applyStores (Spill.saves v (base v) slots) m

def opened (v : Registers) (len pos : Nat) :=
  put (put (put v 2 (base v)) 7 len) 17 pos

def splitHeader (w : Registers) (p next addr b : Nat) :=
  put (put (put (put w 5 p) 6 next) 13 addr) 15 b

structure Entry (code : List Insn) (start : Nat) : Prop where
  push : ∀ op v, runSegment code op 11 start v =
    let sp := op.plus (v 2) (2^64-112)
    Spill.save op v sp (.read 8 (op.plus (v 12) 8) fun len =>
      .read 8 (op.plus (v 12) 16) fun pos =>
        let t := put (put (put v 2 sp) 7 len) 17 pos
        if pos ≠ len then .tail (address (start+44)) t else .tail (address (start+11)) t) slots
  read : ∀ op w, runSegment code op 5 (start+44) w =
    .read 8 (op.plus (w 12) 0) fun p =>
      let next := op.plus (w 17) 1
      let addr := op.plus p (w 17)
      .write 8 (op.plus (w 12) 16) next <|
      .read 1 (op.plus addr 0) fun b =>
        .tail (address (start+49)) (splitHeader w p next addr b)
  scan : ∀ w, runSegment code rv 1 (start+49) w =
    if w 11 ≠ 0 then .tail (address (start+60)) w else .tail (address (start+50)) w

/-- The 112-byte frame nests a 3904-byte rs_extension frame even in scan mode. -/
structure Caller (domain : Nat → Prop) (v : Registers) (pc p len : Nat) : Prop where
  fits : ∀ i, v i < 2^64
  link : v 1 = address pc
  room : 4016 ≤ v 2
  stack : Mapped domain 4016 (v 2-4016)
  header : Mapped domain 24 (v 12)
  program : Mapped domain len p
  reader : v 12+24 ≤ v 2-4016 ∨ v 2 ≤ v 12
  bytes : p+len ≤ v 2-4016 ∨ v 2 ≤ p

variable {domain : Nat → Prop} {v w : Registers} {pc p len pos d : Nat}
  {m : RAM} {text : List Nat} {s : Cpu} {start : Nat} {b : UInt8} {bs : List UInt8}

theorem spills : ∀ x ∈ slots, 56 ≤ x.2 ∧ x.2+8 ≤ 112 := by decide +kernel

theorem Caller.top (h : Caller domain v pc p len) : base v+112 = v 2 :=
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
    Link.AtPC text domain s 11 (if len-bs.length ≠ len then start+44 else start+11)
      (opened v len (len-bs.length)) (saved v m) := by
  have r := h.keep input
  have := h.room
  have := h.fits 2
  have := r.room
  have sp : rv.plus (v 2) (2^64-112) = base v := by
    change (v 2+(2^64-112)) % 2^64 = v 2-112
    omega
  apply image.segment (by decide : 0 < 11) entry ram
  rw [code.push, sp, show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega)]
  apply Link.Reaches.save (size := 112) (by rw [h.top]; omega) (fun x mem => (spills x mem).2)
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
    Link.AtPC text domain s 11 (start+44) (opened v len (len-(b::bs).length)) (saved v m) := by
  have hit := code.inspect image entry ram h input
  have := input.remaining
  rw [if_pos (show len-(b::bs).length ≠ len by simp only [List.length_cons] at *; omega)] at hit
  exact hit

def consumed (v : Registers) (len : Nat) (b : UInt8) (bs : List UInt8) (m : RAM) :=
  OperandReader.advance (v 12) len (b::bs) 1 (saved v m)

def readRegs (v : Registers) (p len : Nat) (b : UInt8) (bs : List UInt8) :=
  let pos := len-(b::bs).length
  splitHeader (opened v len pos) p (pos+1) (p+pos) b.toNat

theorem Entry.readHeader (code : Entry (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s 11 (start+44) (opened v len (len-(b::bs).length)) (saved v m))
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (b::bs)) :
    Link.AtPC text domain s 16 (start+49)
      (readRegs v p len b bs) (consumed v len b bs m) := by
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
  apply hit.then_segment image (k := 5) (by decide)
  rw [code.read]
  have fields : opened v len n 12 = v 12 ∧ opened v len n 17 = n := ⟨rfl, rfl⟩
  rw [fields.1, fields.2,
    show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (h.fits 12),
    show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus n 1 = n+1 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.header i lo (by omega)) r.data ?_
  dsimp only
  rw [show rv.plus p n = p+n from Nat.mod_eq_of_lt (by omega),
    show rv.plus (p+n) 0 = p+n from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load (fun i lo hi => h.program i (by omega) (by omega)) byte ?_
  exact Link.Reaches.tail _ _ _ _

theorem Entry.mode (code : Entry (loadLinked text 0) start) (image : Link.Image text)
    (load : Link.AtPC text domain s 16 (start+49) w m) :
    Link.AtPC text domain s 17 (if w 11 ≠ 0 then start+60 else start+50) w m := by
  have next := code.scan w
  by_cases scan : w 11 ≠ 0
  · rw [if_pos scan] at next ⊢
    exact load.then_tail image (by decide) next
  rw [if_neg scan] at next ⊢
  exact load.then_tail image (by decide) next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
