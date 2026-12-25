import InputSetupMemory
import InputDebitFields
import Link.Digest
import RegScript.ReleaseMachine

/-! The SIGHASH site, flag mask and seven digest slots occupy Machine
  bytes [96,325). Changing site invalidates the mask and leaves the slots
  intact. A successful host reply fills one slot before its bit is set. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open CSource.Sighash

def SighashCache.slot (v : Registers) (i : Fin 7) : Nat := v 10 + 32 * i.val + 101

structure SighashCache (domain : Nat → Prop) (v : Registers) (m : RAM) (c : Cache) : Prop where
  site : readLE m 4 (v 10+96) = c.site.toNat
  mask : readLE m 1 (v 10+100) = c.mask.toNat
  borrow : ∀ i, SourceOp.Borrow domain m (SighashCache.slot v i) (c.slots i).val

def SighashWrites (v : Registers) (a m : RAM) :=
  ∀ k, k < v 10+96 ∨ v 10+325 ≤ k → a k = m k

variable {domain : Nat → Prop} {v : Registers} {m a z : RAM} {c : Cache}

theorem SighashWrites.trans (last : SighashWrites v z a) (first : SighashWrites v a m) :
    SighashWrites v z m :=
  fun k away => (last k away).trans (first k away)

namespace SighashCache

abbrev empty : Cache := ({} : ReleaseMachine.State).cache

theorem slot.bounds (v : Registers) (i : Fin 7) :
    v 10+101 ≤ slot v i ∧ slot v i+32 ≤ v 10+325 := by
  unfold slot
  omega

theorem keep (old : SighashCache domain v m c)
    (same : ∀ k, v 10+96 ≤ k → k < v 10+325 → a k = m k) :
    SighashCache domain v a c := by
  refine ⟨(read_same _ _ ?_).trans old.site, (read_same _ _ ?_).trans old.mask, ?_⟩
  · exact fun k lo hi => same k lo (by omega)
  · exact fun k lo hi => same k (by omega) (by omega)
  intro i
  have := slot.bounds v i
  apply (old.borrow i).keep
  rw [(c.slots i).property]
  exact fun k lo hi => same k (by omega) (by omega)

theorem machine (old : SighashCache domain v m c)
    (same : ∀ k, v 10 ≤ k → k < v 10+360 → a k = m k) :
    SighashCache domain v a c :=
  old.keep fun k lo hi => same k (by omega) (by omega)

def selectRAM (v : Registers) (m : RAM) (c : Cache) (site : UInt32) :=
  if site = c.site then m else storeLE (storeLE m 4 (v 10+96) site.toNat) 1 (v 10+100) 0

theorem selectRAM.writes (v : Registers) (m : RAM) (c : Cache) (site : UInt32) :
    SighashWrites v (selectRAM v m c site) m := by
  intro k away
  unfold selectRAM
  split
  · rfl
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem select (old : SighashCache domain v m c) (site : UInt32) :
    SighashCache domain v (selectRAM v m c site)
      (if site = c.site then c else {c with site, mask := 0}) := by
  unfold selectRAM
  split
  · exact old
  refine ⟨?_, read_store _ _ _ _ (by decide), ?_⟩
  · rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ site.toNat_lt
  intro i
  apply (old.borrow i).keep
  intro k lo hi
  have := slot.bounds v i
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem outputWrites {i : Fin 7} {reply : Bytes}
    (written : Link.outputRAM m (slot v i) 32 reply a) : SighashWrites v a m := by
  have := slot.bounds v i
  exact fun k away => written.1 k (by omega)

theorem outputMask (old : SighashCache domain v m c) {i : Fin 7} {reply : Bytes}
    (written : Link.outputRAM m (slot v i) 32 reply a) :
    readLE a 1 (v 10+100) = c.mask.toNat := by
  have := slot.bounds v i
  exact (read_same _ _ fun k lo hi => written.1 k (by omega)).trans old.mask

def publishRAM (v : Registers) (a : RAM) (mask : UInt8) :=
  storeLE a 1 (v 10+100) mask.toNat

theorem publishRAM.writes (v : Registers) (a : RAM) (mask : UInt8) :
    SighashWrites v (publishRAM v a mask) a :=
  fun k away => store_outside _ _ _ _ _ (by omega)

/-- The caller supplies only the output guarantee of the successful
    callback. Other slots remain readable, including invalidated ones. -/
theorem install (old : SighashCache domain v m c) (id : UInt8) (ok : id.toNat < 7)
    (d : Digest) (written : Link.outputRAM m (slot v ⟨id.toNat, ok⟩) 32 d.val a) :
    SighashCache domain v (publishRAM v a (c.mask ||| (1 <<< id)))
      {c with mask := c.mask ||| (1 <<< id)
              slots := fun j => if j.val = id.toNat then d else c.slots j} := by
  let i : Fin 7 := ⟨id.toNat, ok⟩
  have edge := slot.bounds v i
  change Link.outputRAM m (slot v i) 32 d.val a at written
  refine ⟨?_, read_store _ _ _ _ (UInt8.toNat_lt _), ?_⟩
  · unfold publishRAM
    rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    exact (read_same _ _ fun k lo hi => written.1 k (by omega)).trans old.site
  intro j
  have start := slot.bounds v j
  dsimp only
  split
  · rename_i eq
    have same : j = i := Fin.ext eq
    subst j
    have mapped := (old.borrow i).mapped
    have room := (old.borrow i).room
    rw [(c.slots i).property] at mapped room
    apply (written.borrow room mapped d.property).keep
    exact fun k lo hi => store_outside _ _ _ _ _ (by omega)
  rename_i ne
  have apart : slot v i+32 ≤ slot v j ∨ slot v j+32 ≤ slot v i := by
    simp only [slot, i]
    omega
  apply (old.borrow j).keep
  rw [(c.slots j).property]
  intro k lo hi
  exact (store_outside _ _ _ _ _ (by omega)).trans (written.1 k (by omega))

theorem hit (old : SighashCache domain v m c) (host : HostDigest) (flag : UInt8)
    (ok : (VM.CCrypto.sighashSlot flag).toNat < 7)
    (found : (c.mask &&& (1 <<< VM.CCrypto.sighashSlot flag) != 0) = true) :
    let i : Fin 7 := ⟨(VM.CCrypto.sighashSlot flag).toNat, ok⟩
    cached host c flag = some (c.slots i, c) ∧
      SourceOp.Borrow domain m (slot v i) (c.slots i).val := by
  intro i
  exact ⟨by simp only [cached, dif_pos ok, if_pos found, pure]; rfl, old.borrow i⟩

theorem miss (old : SighashCache domain v m c) {host : HostDigest} {flag : UInt8}
    (ok : (VM.CCrypto.sighashSlot flag).toNat < 7)
    (absent : ¬(c.mask &&& (1 <<< VM.CCrypto.sighashSlot flag) != 0) = true)
    (d : Digest) (called : host c.site flag = some d)
    (written : Link.outputRAM m (slot v ⟨(VM.CCrypto.sighashSlot flag).toNat, ok⟩) 32 d.val a) :
    let i : Fin 7 := ⟨(VM.CCrypto.sighashSlot flag).toNat, ok⟩
    let z := publishRAM v a (c.mask ||| (1 <<< VM.CCrypto.sighashSlot flag))
    ∃ next, cached host c flag = some (d,next) ∧ SighashCache domain v z next ∧
      SourceOp.Borrow domain z (slot v i) d.val := by
  intro i z
  have next := old.install _ ok d written
  refine ⟨_, ?_, next, ?_⟩
  · simp only [cached, dif_pos ok, if_neg absent, called, bind, Option.bind_some, pure]
  simpa only [i, ↓reduceIte] using next.borrow i

end SighashCache

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

namespace RegScript.RV64.SailProof.Input

open WalkBatch.Preflight.Replay

variable {domain : Nat → Prop} {v caller : Registers} {a m : RAM} {ticks : UInt32}
  {base p env stream len wire bytes pc : Nat}

/-- The machine clear covers every cache byte. The input fields and
    the two receipt stores avoid that interval. -/
theorem debitRAM.sighashCache (stack : Stack domain base caller pc m)
    (eq : a = setupRAM m base p env stream len wire bytes ticks)
    (machine : v 10 = base+64) :
    SighashCache domain v (debitRAM a base bytes ticks) SighashCache.empty := by
  have := stack.top
  have := stack.room
  have zero (n k : Nat) (lo : v 10+96 ≤ k) (hi : k+n ≤ v 10+325) :
      readLE (debitRAM a base bytes ticks) n k = readLE (fun _ => 0) n k := by
    refine read_same _ _ ?_
    intro j bottom top
    rw [debitRAM.same (by omega), eq]
    unfold setupRAM machineRAM
    iterate 9 rw [store_outside _ _ _ _ _ (by omega)]
    exact if_pos (by omega)
  refine ⟨zero 4 _ (by omega) (by omega), zero 1 _ (by omega) (by omega), ?_⟩
  intro i
  have := SighashCache.slot.bounds v i
  change SourceOp.Borrow domain _ _ (List.replicate 32 0)
  refine ⟨by rw [List.length_replicate]; omega, ?_, ?_⟩
  · rw [List.length_replicate]
    exact fun j lo hi => stack.mapped j (by omega) (by omega)
  intro j b found
  obtain ⟨pos, eq⟩ := List.getElem?_eq_some_iff.mp found
  simp only [List.length_replicate] at pos
  rw [zero 1 _ (by omega) (by omega), ← eq, List.getElem_replicate]
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
