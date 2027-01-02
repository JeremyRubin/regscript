import ExecHashSelect

/-! The CHAIN and PATH headers use byte calls that advance the
  program reader, with failure returning through the common epilogue. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m a z : RAM}
  {text : List Nat} {pc fuel start byte site ret slot p len : Nat}
  {b : UInt8} {bs : Bytes}

structure ReadCheck (code : List Insn) (site exit : Nat) : Prop where
  test : ∀ w, runSegment code rv 1 site w =
    if w 10 = 0 then .tail (address exit) w else .tail (address (site+1)) w

theorem ReadCheck.reject (code : ReadCheck (loadLinked text 0) site (start+401))
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site w m) (active : Active domain v w pc m)
    (failed : w 10 = 0) : PolicyOp.Answer text domain s v pc m false := by
  have check := code.test w
  rw [if_pos failed] at check
  exact active.toFrame.answer layout image (hit.then_tail image (by decide) check) failed

theorem ReadCheck.pass {exit : Nat} (code : ReadCheck (loadLinked text 0) site exit)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w m) (ok : w 10 = 1) :
    Link.AtPC text domain s (fuel+1) (site+1) w m := by
  have check := code.test w
  rw [ok, if_neg (by decide)] at check
  exact hit.then_tail image (by decide) check

def HeaderWrites (v : Registers) (a m : RAM) :=
  ∀ i, (i < base v ∨ base v+1240 ≤ i) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

theorem HeaderWrites.trans (later : HeaderWrites v z a) (prior : HeaderWrites v a m) :
    HeaderWrites v z m := fun i area rd => (later i area rd).trans (prior i area rd)

def byteRAM (v : Registers) (slot len : Nat) (b : UInt8) (bs : Bytes) (m : RAM) :=
  operandByteRAM (v 11) (base v+slot) len (b::bs) m

theorem byteRAM.keep {i : Nat} (away : i ≠ base v+slot)
    (rd : i < v 11+16 ∨ v 11+24 ≤ i) : byteRAM v slot len b bs m i = m i := by
  unfold byteRAM operandByteRAM
  exact (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ rd)

theorem byteRAM.writes (inside : slot < 1240) :
    HeaderWrites v (byteRAM v slot len b bs m) m :=
  fun _ area rd => byteRAM.keep (by omega) rd

/-- A successful byte read writes the local slot and the reader's cursor.
    All saved registers remain available for the next helper call. -/
theorem Active.readByte (active : Active domain v w pc m)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel byte w m)
    (link : w 1 = address ret) (rd : w 10 = v 11) (dst : w 11 = base v+slot)
    (inside : slot < 1240) (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (b::bs)) :
    let a := byteRAM v slot len b bs m
    ∃ u, Active domain v u pc a ∧ u 10 = 1 ∧ readLE a 1 (base v+slot) = b.toNat ∧
      OperandReader (v 11) p len a bs ∧ u 19 = w 19 ∧ Link.AtPC text domain s (fuel+12) ret u a := by
  have := active.stack.top
  have := active.stack.fits 2
  obtain ⟨_, steps, ready, ram⟩ := hit
  obtain ⟨u, kept, ok, done, more, ready'⟩ := verifier_byte leaf ready ram link
    (by rw [rd]; exact mapped) (fun _ => wire) (bs := b::bs)
    (by rw [rd]; exact input) (by omega)
  rw [rd, dst] at ready'
  exact ⟨u, active.keep kept (fun i lo hi => byteRAM.keep (by omega) (by omega)), ok,
    read_store _ _ _ _ b.toNat_lt, input.byte _ (by omega) (by omega),
    kept 19 rfl, done, steps.append more, ready'⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
