import Link.Epilogue
import Link.Fill
import Link.Spills
import RegScript.RV.Transfer

/-! Direct compact Zstd entry. The wrapper rejects lengths over 128 KiB
  before calling memset. For smaller requests it builds Output on the
  stack and calls the common decoder with the original input span. -/
namespace RegScript.RV64.SailProof.ZstdOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def slots : List (Nat × Nat) := [(1,232),(8,224),(9,216),(18,208),(19,200),(20,192)]

def guardRegs (op : Alu) (w : Registers) (sp : Nat) :=
  put (put (put w 2 sp) 9 (op.plus (w 13) 0)) 13 131072

def clearRegs (op : Alu) (w : Registers) :=
  let dst := op.plus (w 2) 16
  let t := put (put (put (put w 8 (op.plus (w 14) 0)) 13 dst)
    18 (op.plus (w 12) 0)) 12 (op.plus 0 176)
  put (put (put (put t 19 (op.plus (w 10) 0)) 10 (op.plus dst 0))
    20 (op.plus (w 11) 0)) 11 (op.plus 0 0)

def decodeRegs (op : Alu) (w : Registers) :=
  put (put (put (put w 13 (op.plus (w 2) 8)) 10 (op.plus (w 19) 0))
    11 (op.plus (w 20) 0)) 12 (op.plus (w 18) 0)

structure EntryCode (code : List Insn) (start decoder : Nat) : Prop where
  check : ∀ op w, runSegment code op 10 start w =
    let sp := op.plus (w 2) (2^64-240)
    let t := guardRegs op w sp
    Spill.save op w sp (if 131072 ≥ w 14 then .tail (address (start+12)) t
      else .tail (address (start+10)) t) slots
  reject : ∀ op w, runSegment code op 2 (start+10) w =
    .tail (address (start+30)) (put w 10 (op.plus 0 0))
  prepare : ∀ op w, runSegment code op 8 (start+12) w =
    .tail (address (start+20)) (clearRegs op w)
  clear : Replay.callTarget code (start+20) = some (address 49153)
  init : ∀ op w, runSegment code op 6 (start+22) w =
    (.write 8 (op.plus (w 2) 8) (w 9) <|
    .write 4 (op.plus (w 2) 20) (op.low (w 8)) <|
    .tail (address (start+28)) (decodeRegs op w))
  call : Replay.callTarget code (start+28) = some (address decoder)
  pop : Link.Epilogue code (start+30) 240 slots

def stack (v : Registers) := v 2-240
def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (stack v) slots) m
def cleared (v : Registers) (m : RAM) := Link.fillBytes (saved v m) (stack v+16) 0 176
def direct (v : Registers) (m : RAM) :=
  storeLE (storeLE (cleared v m) 8 (stack v+8) (v 13)) 4 (stack v+20) (v 14)

structure Entry (domain : Nat → Prop) (v : Registers) : Prop where
  fits : ∀ i, v i < 2^64
  space : 240 ≤ v 2
  mapped : Mapped domain 240 (stack v)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w v t : Registers} {pc start decoder fuel : Nat}

theorem Entry.top (h : Entry domain v) : stack v+240 = v 2 := Nat.sub_add_cancel h.space

theorem inside : ∀ x ∈ slots, x.2+8 ≤ 240 := by decide

theorem direct.keep {k : Nat} (away : k < stack v ∨ v 2 ≤ k) (room : 240 ≤ v 2) :
    direct v m k = m k := by
  have : stack v+240 = v 2 := Nat.sub_add_cancel room
  rw [direct, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    cleared, Link.fillBytes, if_neg (by omega)]
  apply Spill.untouched_byte
  intro x mem
  have := inside x mem
  omega

theorem direct.words (h : Entry domain v) (small : v 14 ≤ 131072) :
    readLE (direct v m) 8 (stack v+8) = v 13 ∧
    readLE (direct v m) 4 (stack v+16) = 0 ∧
    readLE (direct v m) 4 (stack v+20) = v 14 ∧
    ∀ k, stack v+24 ≤ k → k < stack v+192 → direct v m k = 0 := by
  refine ⟨?_, ?_, read_store _ _ _ _ (by omega), ?_⟩
  · refine Eq.trans (read_same _ _ ?_) (read_store (cleared v m) _ _ _ (h.fits 13))
    exact fun k lo hi => store_outside _ _ _ _ _ (by omega)
  · refine Eq.trans (read_same (other := fun _ => 0) _ _ ?_) rfl
    intro k lo hi
    rw [direct, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      cleared, Link.fillBytes, if_pos (by omega)]
    rfl
  intro k lo hi
  rw [direct, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    cleared, Link.fillBytes, if_pos (by omega)]
  rfl

theorem EntryCode.enter (code : EntryCode (loadLinked text 0) start decoder)
    (image : Link.Image text) (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Entry domain v) :
    Link.AtPC text domain s 10 (if 131072 ≥ v 14 then start+12 else start+10)
      (guardRegs rv v (stack v)) (saved v m) := by
  have := h.fits 2
  have := h.top
  have move : rv.plus (v 2) (2^64-240) = stack v := by
    change (v 2+(2^64-240)) % 2^64 = _
    omega
  apply image.segment (dest := address (if 131072 ≥ v 14 then start+12 else start+10))
    (v := guardRegs rv v (stack v)) (after := saved v m) (by decide) entry ram
  rw [code.check, move]
  apply Link.Reaches.save (size := 240) (by omega) inside
  split <;> exact Link.Reaches.tail _ _ _ _

theorem EntryCode.finish (code : EntryCode (loadLinked text 0) start decoder)
    (image : Link.Image text) (h : Entry domain v) (link : v 1 = address pc)
    (hit : Link.AtPC text domain s fuel (start+30) w a) (sp : w 2 = stack v)
    (fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i)
    (live : ∀ k, stack v+192 ≤ k → k < v 2 → a k = saved v m k) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧ Link.AtPC text domain s (fuel+8) pc t a := by
  apply code.pop.run image hit (by rw [sp, h.top]) (h.fits 2) link
    (by decide) (by decide) (by decide) fixed
  intro x mem
  have := inside x mem
  have := (show ∀ y ∈ slots, 192 ≤ y.2 by decide) x mem
  have := h.top
  rw [sp]
  refine ⟨inside x mem, fun k lo hi => h.mapped k (by omega) (by omega), ?_⟩
  exact (read_same _ _ (fun k lo hi => live k (by omega) (by omega))).trans
    (Link.saved_words (size := 240) h.fits inside (by decide) x mem)

theorem EntryCode.oversize (code : EntryCode (loadLinked text 0) start decoder)
    (image : Link.Image text) (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Entry domain v) (link : v 1 = address pc) (large : 131072 < v 14) :
    ∃ t, Preserved v t ∧ t 10 = 0 ∧ Link.AtPC text domain s 20 pc t (saved v m) := by
  have hit := code.enter image entry ram h
  rw [if_neg (by omega)] at hit
  have pop := hit.then_tail image (by decide) (code.reject _ _)
  refine code.finish image h link pop rfl ?_ (fun _ _ _ => rfl)
  intro i quiet ne free
  have other : i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 13 := by simp [slots] at free; simp [volatile] at quiet; omega
  simp only [guardRegs, put, other, ne, ↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
