import WalkExtendedStreamCode
import VerifierOperandReader

/-! During stream header decoding only the reader position and the
  five local bytes holding the fields may change. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch.Extended Extensions StreamingSha

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start byte fuel site pos off : Nat}
  {bs rest xs : Bytes} {x y z b : UInt8} {f : Fields}

def Outside (v : Registers) (a m : RAM) :=
  ∀ i, (i < base v+1236 ∨ base v+1241 ≤ i) →
    (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

structure Cursor (domain : Nat → Prop) (v w : Registers) (pc p len : Nat)
    (a m : RAM) (bs : Bytes) : Prop extends Frame domain v w pc a where
  machine : w 8 = v 10
  dst : w 9 = v 13
  reader : w 18 = v 11
  execute : w 19 = 0
  above : v 2 ≤ v 11
  header : Mapped domain 24 (v 11)
  wire : Mapped domain len p
  apart : p+len ≤ base v ∨ v 2 ≤ p
  input : OperandReader (v 11) p len a bs
  same : Outside v a m

theorem Cursor.temp (h : Cursor domain v w pc p len a m bs)
    (i n : Nat) (ok : volatile i = true ∨ i = 1) :
    Cursor domain v (put w i n) pc p len a m bs := by
  have ne : i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 18 ∧ i ≠ 19 := by simp [volatile] at ok; omega
  have allowed : volatile i = true ∨ i ∈ slots.map Prod.fst := by
    rcases ok with ok | rfl
    · exact .inl ok
    exact .inr (by decide)
  exact { h with toFrame := h.toFrame.put i n allowed
                 machine := (if_neg (Ne.symm ne.1)).trans h.machine
                 dst := (if_neg (Ne.symm ne.2.1)).trans h.dst
                 reader := (if_neg (Ne.symm ne.2.2.1)).trans h.reader
                 execute := (if_neg (Ne.symm ne.2.2.2)).trans h.execute }

theorem Cursor.addr (h : Cursor domain v w pc p len a m bs) (low : pos < 3904) :
    rv.plus (w 2) pos = base v + pos := by
  have := h.stack.top
  have := h.stack.fits 2
  rw [h.sp]; exact Nat.mod_eq_of_lt (by omega)

theorem Cursor.local (h : Cursor domain v w pc p len a m bs) (low : pos < 3904) :
    Mapped domain 1 (base v + pos) :=
  fun i lo hi => h.stack.mapped i (by omega) (by omega)

theorem Cursor.store (h : Cursor domain v w pc p len a m bs)
    (n : Nat) (low : 1236 ≤ pos) (high : pos ≤ 1240) :
    Cursor domain v w pc p len (storeLE a 1 (base v+pos) n) m bs := by
  have := h.stack.top
  have := h.above
  have := h.apart
  refine { h with
    toFrame := h.toFrame.keep (fun _ _ => rfl) (fun i lo hi => store_outside _ _ _ _ _ (by omega))
    input := h.input.keep ?_
    same := fun i out rd => (store_outside _ _ _ _ _ (by omega)).trans (h.same i out rd) }
  exact fun i region => store_outside _ _ _ _ _ (by omega)

abbrev Field (v : Registers) (a : RAM) (i x : Nat) :=
  readLE a 1 (base v + i) = x

theorem Cursor.read {fail : Nat} (h : Cursor domain v w pc p len a m (x::bs))
    (code : ByteCall (loadLinked text 0) byte site pos fail)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel site w a)
    (low : 1236 ≤ pos) (high : pos ≤ 1240) :
    ∃ n t c, Cursor domain v t pc p len c m bs ∧ Field v c pos x.toNat ∧
      (∀ i, i ≤ 1240 → i ≠ pos → readLE c 1 (base v + i) = readLE a 1 (base v + i)) ∧
      Link.AtPC text domain s n (site+5) t c := by
  have setup := code.setup rv w
  rw [Replay.direct_call code.call] at setup
  have call := hit.then_tail leaf.toImage (by decide) setup
  let u := put (loadArgs rv w pos) 1 (address (site+4))
  have next : Cursor domain v u pc p len a m (x::bs) :=
    ((h.temp 11 _ (.inl rfl)).temp 10 _ (.inl rfl)).temp 1 _ (.inr rfl)
  have rd : u 10 = v 11 := by
    change rv.plus (w 18) 0 = _
    rw [h.reader]; exact Nat.mod_eq_of_lt (h.stack.fits 11)
  have := h.above
  have := h.stack.top
  have := h.stack.fits 2
  have := h.apart
  obtain ⟨t, held, ok, back, input, field⟩ := operand_byte (v := u) (pc := site+4)
    leaf call rfl rd (h.addr (pos := pos) (by omega)) h.header h.wire h.input
    (by omega) (by omega) (by omega)
  have check := code.test t
  rw [ok, if_neg (by decide)] at check
  let c := storeLE (OperandReader.advance (v 11) len (x::bs) 1 a) 1 (base v+pos) x.toNat
  have same (i : Nat) (out : i ≠ base v+pos) (away : i < v 11+16 ∨ v 11+24 ≤ i) :
      c i = a i := by
    unfold c OperandReader.advance
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  refine ⟨_, t, c, ⟨next.toFrame.keep held (fun i lo hi => same i (by omega) (by omega)),
    (held 8 rfl).trans h.machine, (held 9 rfl).trans h.dst,
    (held 18 rfl).trans h.reader, (held 19 rfl).trans h.execute,
    h.above, h.header, h.wire, h.apart, input,
    fun i out away => (same i (by omega) away).trans (h.same i out away)⟩, field, ?_,
    back.then_tail leaf.toImage (by decide) check⟩
  exact fun i lo ne => read_same _ _ fun j l r => same j (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
