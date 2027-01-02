import WalkOperandSwitch
import WalkByte
import WalkTake

/-! Family d peeks at its selector before deciding whether to delegate
to the base decoder or advance the reader and split out a packed row. -/
namespace RegScript.RV64.SailProof.WalkBatch.Unary

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def peeked (op : Alu) (w : Registers) (k : Nat) :=
  put (put (put w 5 (op.plus (w 5) (w 6))) 9 k) 10 (op.plus 0 47)

def advanced (op : Alu) (w : Registers) :=
  let t := put (put w 17 (op.plus (w 17) 2)) 11 (op.mask (w 9) 15)
  put (put t 15 (op.plus 0 63)) 10 (op.plus (w 19) 0)

def txArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 12) 0)) 12 (op.plus (w 9) 0)

structure Code (code : List Insn) (start : Nat) : Prop where
  more : ∀ w, runSegment code rv 1 (start+212) w =
    if w 6 ≠ w 7 then .tail (address (start+261)) w else .tail (address (start+213)) w
  missing : ∀ op w, runSegment code op 2 (start+213) w =
    .tail (address (start+170)) (put w 10 (op.plus 0 0))
  tag : ∀ op w, runSegment code op 4 (start+261) w =
    .read 1 (op.plus (op.plus (w 5) (w 6)) 0) fun k =>
      let t := peeked op w k
      if op.plus 0 47 < k then .tail (address (start+357)) t else .tail (address (start+265)) t
  advance : ∀ op w, runSegment code op 7 (start+357) w =
    (.write 8 (op.plus (w 12) 16) (op.plus (w 17) 2) <|
    .write 1 (op.plus (w 2) 8) (op.byte (op.mask (w 9) 15)) <|
      if op.plus 0 63 < w 9 then .tail (address (start+424)) (advanced op w)
      else .tail (address (start+364)) (advanced op w))
  field : ∀ op w, runSegment code op 2 (start+424) w =
    let t := put w 15 (op.plus 0 79)
    if op.plus 0 79 < w 9 then .tail (address (start+458)) t else .tail (address (start+426)) t
  tx : ∀ op w, runSegment code op 3 (start+426) w =
    .tail (address (start+151)) (txArgs op w)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers}
  {pc p len start fuel : Nat} {m : RAM} {b kind : UInt8} {bs : List UInt8}

structure Fields (v w : Registers) (b : UInt8) (p len pos : Nat) : Prop where
  mode : w 8 = v 11
  rd : w 12 = v 12
  dst : w 13 = lo b
  machine : w 19 = v 10
  site : w 17 = pos
  bytes : w 5 = p
  next : w 6 = pos+1
  end_ : w 7 = len

theorem fields (family : b.toNat / 16 = 13)
    (keep : Stable (fetched v p len b bs) w) (h : Caller domain v pc p len) :
    Fields v w b p len (len-(b::bs).length) := by
  have ok : b ≠ 0x50 ∧ ¬extended b :=
    (show ∀ i : Fin 256, let x := UInt8.ofFin i
      x.toNat / 16 = 13 → x ≠ 0x50 ∧ ¬extended x by decide +kernel) b.toFin family
  obtain ⟨mode,rd,_,dst,machine,_⟩ := keep.fields h ok.1 ok.2
  unfold fetched prepared at keep
  rw [if_neg ok.1,if_neg ok.2] at keep
  split at keep <;> exact ⟨mode,rd,dst,machine,
    keep 17 (by decide) (by omega) (by omega),keep 5 (by decide) (by omega) (by omega),
    keep 6 (by decide) (by omega) (by omega),keep 7 (by decide) (by omega) (by omega)⟩

theorem route (family : b.toNat / 16 = 13) : handler b = 212 :=
  (show ∀ i : Fin 256, let x := UInt8.ofFin i
    x.toNat / 16 = 13 → handler x = 212 by decide +kernel) b.toFin family

def Peek (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc start : Nat)
    (b kind : UInt8) (p len : Nat) (bs : List UInt8) (m : RAM) :=
  ∃ n w, Frame domain v pc w m ∧
    Fields v w b (p+(len-(kind::bs).length)) len (len-(b::kind::bs).length) ∧
    w 9 = kind.toNat ∧ Link.AtPC text domain s n
      (if 47 < kind.toNat then start+357 else start+265) w m

theorem Code.peek (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (family : b.toNat / 16 = 13)
    (entry : AtHandler text domain s start pc v (fetched v p len b (kind::bs)) m (handler b))
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (kind::bs))
    (room : (b::kind::bs).length ≤ len) :
    Peek text domain s v pc start b kind p len bs m := by
  rw [route family] at entry
  obtain ⟨n,w,keep,frame,hit⟩ := entry
  have f := fields family keep h
  have := input.range
  simp only [List.length_cons] at room
  have pos : w 6 = len-(kind::bs).length := by
    rw [f.next]; simp only [List.length_cons]; omega
  have test := code.more w
  rw [if_pos (show w 6 ≠ w 7 by rw [pos,f.end_]; simp only [List.length_cons]; omega)] at test
  have first := hit.then_tail image (by decide) test
  let t := peeked rv w kind.toNat
  have addr : rv.plus (w 5) (w 6) = p+(len-(kind::bs).length) := by
    rw [f.bytes, pos]
    exact Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)
  have live : Frame domain v pc t m := by
    unfold t peeked
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  refine ⟨n+1+4,t,live,⟨f.mode,f.rd,f.dst,f.machine,f.site,addr,f.next,f.end_⟩,rfl,?_⟩
  apply first.then_segment image (by decide)
  rw [code.tag,addr, show rv.plus (p+(len-(kind::bs).length)) 0 = p+(len-(kind::bs).length)
    from Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)]
  refine Link.Reaches.load (fun i lo hi => h.program i (by simp only [List.length_cons] at *; omega)
    (by simp only [List.length_cons] at *; omega)) input.head ?_
  dsimp only
  rw [show rv.plus 0 47 = 47 by rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

def offset (kind : UInt8) :=
  if 63 < kind.toNat then (if 79 < kind.toNat then 458 else 426) else 364

def slot (v : Registers) (len : Nat) (kind : UInt8) (bs : List UInt8) (m : RAM) :=
  storeLE (OperandReader.advance (v 12) len (kind::bs) 1 m) 1 (base v+8) (lo kind)

def Consumed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc start : Nat)
    (b kind : UInt8) (p len : Nat) (bs : List UInt8) (m : RAM) :=
  let a := slot v len kind bs m
  ∃ n w, Frame domain v pc w a ∧ Outside v a m ∧ OperandReader (v 12) p len a bs ∧
    w 8 = v 11 ∧ w 9 = kind.toNat ∧ w 10 = v 10 ∧ w 11 = lo kind ∧ w 12 = v 12 ∧
    w 13 = lo b ∧ w 19 = v 10 ∧ Link.AtPC text domain s n (start+offset kind) w a

theorem Code.consume (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (peek : Peek text domain s v pc start b kind p len bs m)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (kind::bs))
    (room : (b::kind::bs).length ≤ len) (packed : 47 < kind.toNat) :
    Consumed text domain s v pc start b kind p len bs m := by
  obtain ⟨n,w,frame,f,tag,hit⟩ := peek
  rw [if_pos packed] at hit
  have := h.top
  have := h.reader
  have := h.room
  have := h.bytes
  have := h.fits 2
  have := input.fits
  have := input.room
  simp only [List.length_cons] at room
  let t := advanced rv w
  let a := slot v len kind bs m
  have out : Outside v a m := by
    intro i stack cursor
    unfold a slot OperandReader.advance
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]
  have rest : OperandReader (v 12) p len a bs := by
    apply (input.skip (k := 1) (by simp)).keep
    intro i src
    exact store_outside _ _ _ _ _ (by omega)
  have held : Frame domain v pc t a := by
    unfold t advanced
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    refine frame.keep (fun _ _ _ => rfl) ?_
    intro i low high
    have := frame.sp
    unfold a slot OperandReader.advance
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  have site : rv.plus (w 17) 2 = len-(kind::bs).length+1 := by
    rw [f.site]
    simp only [List.length_cons]
    exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
  have next : Link.AtPC text domain s (n+7)
      (if 63 < kind.toNat then start+424 else start+364) t a := by
    apply hit.then_segment image (by decide)
    rw [code.advance,f.rd,frame.sp,site,tag,
      show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus 0 63 = 63 from rfl,
      show rv.byte (rv.mask kind.toNat 15) = lo kind from
        (show ∀ i : Fin 256, rv.byte (rv.mask i.val 15) = lo (UInt8.ofFin i) by
          decide +kernel) kind.toFin]
    refine Link.Reaches.store rfl ?_
    refine Link.Reaches.store rfl ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have machine : t 10 = v 10 := by
    change rv.plus (w 19) 0 = v 10
    rw [f.machine]
    exact Nat.mod_eq_of_lt (h.fits 10)
  have field : t 11 = lo kind := congrArg (fun k => rv.mask k 15) tag
  by_cases upper : 63 < kind.toNat
  · rw [if_pos upper] at next
    have gate := code.field rv t
    rw [show t 9 = kind.toNat from tag, show rv.plus 0 79 = 79 from rfl] at gate
    refine ⟨n+7+2,_,held.write 15 (rv.plus 0 79) (by decide),out,rest,f.mode,tag,machine,
      field,f.rd,f.dst,f.machine,?_⟩
    unfold offset
    rw [if_pos upper]
    split at gate <;> rename_i side
    · rw [if_pos side]; exact next.then_tail image (by decide) gate
    rw [if_neg side]; exact next.then_tail image (by decide) gate
  rw [if_neg upper] at next
  exact ⟨_,_,held,out,rest,f.mode,tag,machine,field,f.rd,f.dst,f.machine,
    by rw [offset,if_neg upper]; exact next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Unary
