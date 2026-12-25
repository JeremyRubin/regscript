import WalkOperand

/-! For a null deque, every live byte outside POLICY and REPEAT
  either ends preflight immediately or enters the base scanner. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Constants (domain : Nat → Prop) (v : Registers) (addr : Nat) (data : List Nat)
    (m : RAM) : Prop extends Link.Rodata domain addr data m where
  covers : addr ≤ 0x1b078 ∧ 0x1b29c ≤ addr+data.length
  stack : addr+data.length ≤ v 2-256 ∨ v 2 ≤ addr
  cursor : addr+data.length ≤ v 12+16 ∨ v 12+24 ≤ addr

structure Ordinary (text bytes : List Nat) (addr start : Nat) (l : Base.Site) : Prop where
  scanner : Base.Scanner text bytes addr l
  exit_ : ScanExit text start
  mode : ∀ w, runSegment (loadLinked text 0) rv 1 (start+191) w =
    if w 11 = 0 then .tail (address (start+198)) w else .tail (address (start+192)) w
  call : BaseCall (loadLinked text 0) (start+192) l

variable {domain : Nat → Prop} {v : Registers} {pc p len pos addr start : Nat}
  {m a c : RAM} {s : Cpu} {text bytes : List Nat} {bs wire : List UInt8} {b : UInt8}
  {l : Base.Site}

theorem Outside.trans (ab : Outside v a m) (bc : Outside v m c) : Outside v a c :=
  fun i stack cursor => (ab i stack cursor).trans (bc i stack cursor)

theorem Caller.consumedOutside (h : Caller domain v pc p len) :
    Outside v (consumed v len b bs m) m := by
  intro i stack cursor
  rw [consumed, OperandReader.advance, store_outside _ _ _ _ _ cursor]
  apply Spill.untouched_byte
  intro x mem
  have := spills x mem
  have := h.top
  have := h.room
  omega

theorem Constants.keep (rom : Constants domain v addr bytes m) (same : Outside v a m) :
    Constants domain v addr bytes a := by
  refine ⟨⟨rom.mapped, ?_⟩, rom.covers, rom.stack, rom.cursor⟩
  intro i bound
  have := rom.stack
  have := rom.cursor
  exact (same _ (by omega) (by omega)).trans (rom.bytes i bound)

theorem Constants.safe (rom : Constants domain v addr bytes m) :
    0x1b29c ≤ v 2-256 ∨ v 2 ≤ 0x1b28c := by
  have := rom.stack
  have := rom.covers
  omega

theorem ordinary_atom (policy : b.toNat / 16 ≠ 11) (loop : b ≠ 0x50)
    (normal : ¬ early b) :
    b.toNat / 16 ≠ 5 ∧ b ≠ 0xcf ∧ ∃ atom : Wire.CScanBase.Atom, b.toNat / 16 = atom.family := by
  have other : b.toNat / 16 ≠ 2 ∧ b.toNat / 16 ≠ 8 ∧ b.toNat / 16 ≠ 15 ∧
      b.toNat / 16 ≠ 5 ∧ b ≠ 0xcf :=
    (show ∀ i : Fin 256, UInt8.ofFin i ≠ 0x50 → ¬ early (UInt8.ofFin i) →
      i.val / 16 ≠ 2 ∧ i.val / 16 ≠ 8 ∧ i.val / 16 ≠ 15 ∧
      i.val / 16 ≠ 5 ∧ UInt8.ofFin i ≠ 0xcf by decide +kernel) b.toFin loop normal
  refine ⟨other.2.2.2.1, other.2.2.2.2, ?_⟩
  have := b.toNat_lt
  have low : b.toNat / 16 < 16 := by omega
  generalize b.toNat / 16 = i at policy other low ⊢
  have cases : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 9 ∨
      i = 10 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨.read, h⟩
  · exact ⟨.hash, h⟩
  · exact ⟨.slice, h⟩
  · exact ⟨.joinBits, h⟩
  · exact ⟨.join, h⟩
  · exact ⟨.path, h⟩
  · exact ⟨.digits, h⟩
  · exact ⟨.sumAbs, h⟩
  · exact ⟨.equal, h⟩
  · exact ⟨.sighash, h⟩
  · exact ⟨.chain, h⟩

theorem Ordinary.scan (code : Ordinary text bytes addr start l)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (null : readLE (consumed v len b bs m) 8 (v 10+352) = 0)
    (rom : Constants domain v addr bytes m) (policy : b.toNat / 16 ≠ 11) (loop : b ≠ 0x50) :
    OperandStep text domain s v pc p len m (Wire.frame b bs) := by
  have same : Outside v (consumed v len b bs m) m := h.consumedOutside
  by_cases marked : early b
  · have result := headers.flat.run (work := ⟨0,0⟩) (calls := 0) entry ram h input bound field
      null (fun _ exec => False.elim (scan exec))
    rw [FlatResult, if_pos marked] at result
    rw [result.1]
    exact ⟨_, same, result.2⟩
  obtain ⟨other, ordinary, atom, family⟩ := ordinary_atom policy loop marked
  have branch := headers.scan entry ram h input bound field null scan
    ⟨fun _ => marked, fun ne => False.elim (ne rfl)⟩ (fun ne => False.elim (ne rfl))
  rw [offset, if_pos (.inl rfl), commonHandler, if_neg policy, if_neg other] at branch
  obtain ⟨cost, w, keep, frame, hit⟩ := branch
  have mode : w 11 = v 11 := keep 11 (by decide) (by decide) (by decide) (by decide)
  have test := code.mode w
  rw [if_neg (by rw [mode]; exact scan)] at test
  have rd : w 12 = v 12 := keep 12 (by decide) (by decide) (by decide) (by decide)
  have upper : w 14 = b.toNat / 16 :=
    (keep 14 (by decide) (by decide) (by decide) (by decide)).trans (Nat.shiftRight_eq_div_pow _ 4)
  obtain ⟨_, _, _, live, changed, out, back⟩ := code.call.run code.scanner
    (hit.then_tail headers.image (by decide) test) frame h (h.afterHeader input)
    (rom.keep same).toRodata rom.safe rd upper atom family ordinary
  exact out.step (changed.trans same) (code.exit_.ordinary back live)

theorem Ordinary.preflight (code : Ordinary text bytes addr start l)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (null : readLE (consumed v len b bs m) 8 (v 10+352) = 0)
    (rom : Constants domain v addr bytes m) (policy : b.toNat / 16 ≠ 11) (loop : b ≠ 0x50)
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12) :
    OperandReply text domain s v pc p m wire (Native.Scan.step wire ⟨pos, len, fs⟩) :=
  (code.scan headers entry ram h input scan bound field null rom policy loop).flat
    state ok wireAt input apart

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
