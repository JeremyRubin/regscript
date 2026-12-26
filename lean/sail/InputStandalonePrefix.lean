import InputPrefixGate
import InputWitnessCount
import InputPrefixLinked
import VerifierEntry

/-! The standalone wrapper passes a null pool pointer. Only the pooled
  branch substitutes a wire length for the decoded descriptor length. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {m : RAM} {r w : Registers}
  {fuel len stream wire bytes callback : Nat}

def directWire (op : Alu) (w : Registers) :=
  put (put w 14 0x3d1000) 14 (op.plus 0x3d1000 (2^64-1792))

structure StandalonePrefix (c : List Insn) : Prop where
  enter : ∀ op w, runSegment c op 5 0 w =
    let t := put (put (put (put w 16 (op.plus (w 14) 0)) 14 (op.plus 0 0)) 15
      (op.plus 0 0)) 6 (auipc (address 3) 0)
    dispatch c.length (jalrTarget (t 6) 704) t (runSegment c op 0)
  direct : ∀ op w, runSegment c op 3 (inputBase+44) w =
    let t := directWire op w
    if t 14 < w 5 then .tail (address (inputBase+100)) t else .tail (address (inputBase+47)) t

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem standalone_prefix : StandalonePrefix code := by
  constructor <;> intro op w <;> rfl

theorem StandalonePrefix.wrapper {image : List Nat}
    (body : StandalonePrefix (loadLinked image 0)) (link : Link.Image image)
    (entry : Ready s r (ptr 0)) (ram : Covers s m domain)
    (fits : r 14 < 2^64) :
    Link.AtPC image domain s 5 inputBase (standaloneArgs r) m := by
  apply link.segment (by decide) entry ram
  rw [body.enter, show rv.plus (r 14) 0 = r 14 from Nat.mod_eq_of_lt fits]
  dsimp only
  rw [show auipc (address 3) 0 = address 3 by decide +kernel]
  change Link.Reaches domain (dispatch (loadLinked image 0).length (jalrTarget (address 3) 704)
    (standaloneArgs r) (runSegment (loadLinked image 0) rv 0)) _ _
  rw [show jalrTarget (address 3) 704 = address inputBase by decide +kernel, dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

private theorem directLive (same : Scratch (gateRegs r callback) w)
    (sum : w 17 = 1 + itemSize len) (size : w 5 = bytes) :
    PrefixRegs r (directWire rv w) len callback bytes := by
  have keep (i : Nat) (ok : i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 17) : w i = gateRegs r callback i :=
    same i ok.1 ok.2.1 ok.2.2
  refine ⟨?_, keep 10 (by decide), keep 11 (by decide), keep 12 (by decide),
    keep 13 (by decide), keep 15 (by decide), keep 16 (by decide), size, sum, keep 28 (by decide)⟩
  intro i quiet
  have free : i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 17 ∧ i ≠ 14 ∧ i ≠ 28 := by
    simp [volatile] at quiet
    omega
  simp only [directWire, put, free, ↓reduceIte]
  rw [keep i ⟨free.1, free.2.1, free.2.2.1⟩]
  simp only [gateRegs, countRegs, resetRegs, put, free, ↓reduceIte]

theorem StandalonePrefix.directPrice {image : List Nat}
    (body : StandalonePrefix (loadLinked image 0)) (link : Link.Image image)
    (c : PrefixCode (loadLinked image 0) inputBase)
    (ready : Ready s r (ptr inputBase)) (mem : Covers s m domain)
    (bounds : Verifier.Inputs r) (noPool : r 15 = 0)
    (args : PrefixInput domain (initial m r) r stream len wire bytes callback) :
    ∃ fuel w, Link.AtPC image domain s fuel (inputBase+47) w (initial m r) ∧
      PrefixRegs r w len callback bytes := by
  have gate := c.gate link ready mem bounds args
  obtain ⟨_, u, priced, same, total, cap⟩ := c.price link gate args.first args.partial
  have second : WitnessItem domain (initial m r) (u 12+16) wire bytes := by
    rw [same 12 (by decide) (by decide) (by decide)]
    exact args.program
  obtain ⟨_, t, checked, saved, sum, size⟩ := c.program link priced cap second args.decoded
  have kept := same.trans saved
  have direct : t 15 = 0 := (show t 15 = r 15 from kept 15 (by decide) (by decide) (by decide)).trans noPool
  have branch := c.pool rv t
  rw [if_pos direct] at branch
  have next := checked.then_tail link (by decide) branch
  have check := body.direct rv t
  dsimp only at check
  rw [show directWire rv t 14 = 4000000 from (show ∀ op : Alu, directWire op t 14 = op.plus 0x3d1000 (2^64-1792) from fun _ => rfl) rv |>.trans (by decide +kernel), size,
    if_neg (Nat.not_lt.mpr args.decoded)] at check
  exact ⟨_, _, next.then_tail link (by decide) check, directLive kept (sum.trans total) size⟩

theorem StandalonePrefix.priced {image : List Nat}
    (body : StandalonePrefix (loadLinked image 0)) (link : Link.Image image)
    (c : PrefixCode (loadLinked image 0) inputBase)
    (entry : Ready s r (ptr 0)) (ram : Covers s m domain)
    (bounds : Verifier.Inputs (standaloneArgs r))
    (args : PrefixInput domain (initial m (standaloneArgs r)) (standaloneArgs r)
      stream len wire bytes callback) :
    ∃ fuel w, Link.AtPC image domain s fuel (inputBase+47) w (initial m (standaloneArgs r)) ∧
      PrefixRegs (standaloneArgs r) w len callback bytes := by
  have out : r 14+20 ≤ 2^64 := bounds.receipt
  obtain ⟨_, first, ready, mem⟩ := body.wrapper link entry ram (by omega)
  obtain ⟨_, w, ⟨back, more, done⟩, regs⟩ := body.directPrice link c ready mem bounds rfl args
  exact ⟨_, w, ⟨back, first.append more, done⟩, regs⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
