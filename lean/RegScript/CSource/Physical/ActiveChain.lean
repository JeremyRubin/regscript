import RegScript.CSource.Hash.ChainInputs
import RegScript.CSource.Physical.ChainTail
import RegScript.Extensions.Instructions

namespace RegScript.CSource.Physical
open VM
open ReleaseMachine (Host)

variable {ctx : Invocation}

private def activeState (ord : Option Nat) (sel packed : UInt8) : ReleaseMachine.Op Bytes :=
  if sel = ChainInputs.rules.witness then
    ReleaseMachine.takeStream (1 + (packed.toNat &&& ChainInputs.rules.mask))
  else ReleaseMachine.source ord sel

/-- Witness bytes, like a PATH node, are independent of the bank and register
slots. Other selectors retain their original span through the prefix reads. -/
private def stateInput (ord : Option Nat) (sel packed : UInt8) :
    Source ctx (activeState ord sel packed) := by
  unfold activeState
  split
  · let n := 1 + (packed.toNat &&& ChainInputs.rules.mask)
    refine ⟨fun m => ((takeStream n).run m).map (fun (v,t) => (.buffer v,t)),?_,?_,?_⟩
    · intro m x t hit
      obtain ⟨⟨v,u⟩,read,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp read
      cases eq
      exact ⟨rfl,rfl⟩
    · intro m x t hit
      obtain ⟨⟨v,u⟩,_,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      rfl
    · intro m
      rw [←(takeStream (ctx := ctx) n).correct m]
      cases (takeStream n).run m <;> rfl
  · exact select ord sel

/-- The indexed branch copies a single byte to the counter. The fetched
digit span may be released before any prefix pop, as in chain. -/
private def activeFirst (ord : Option Nat) (sel : UInt8) : ReleaseMachine.Op Nat := do
  if ChainInputs.rules.first ≤ sel ∧ sel ≤ ChainInputs.rules.last then
    let i ← liftM ord
    let digits ← ReleaseMachine.source ord (sel - ChainInputs.rules.offset)
    return (← liftM digits[i]?).toNat
  let bytes ← ReleaseMachine.source ord sel
  liftM ((WordLoop.index bytes).map UInt64.toNat)

private def firstRead (ord : Option Nat) (sel : UInt8) :
    {a : Action ctx (activeFirst ord sel) // Preserves a.run} := by
  unfold activeFirst
  by_cases indexed : ChainInputs.rules.first ≤ sel ∧ sel ≤ ChainInputs.rules.last
  · rw [if_pos indexed]
    apply readBind (liftAction _) (preserves_lift _); intro i
    apply readBind (source ord _) (select ord _).preserves_load; intro digits
    apply readBind (liftAction _) (preserves_lift _); intro b
    exact ⟨pureAction _,preserves_pure _⟩
  · rw [if_neg indexed]
    apply readBind (source ord _) (select ord _).preserves_load; intro bytes
    exact ⟨liftAction _,preserves_lift _⟩

private theorem withStart (ord : Option Nat) (sel : UInt8) (next : Nat → ReleaseMachine.Op Unit) :
    (do
      let start ← Extensions.chainStart ord sel
      ReleaseMachine.withIndex false start next) =
    (activeFirst ord sel >>= next) := by
  simp only [Extensions.chainStart,activeFirst,ChainInputs.layout]
  split
  · simp [ReleaseMachine.withIndex,guard,unsigned,bind_assoc]
  · simp only [bind_assoc]
    apply bind_same; intro bs
    rw [← ReleaseMachine.withIndex_eq]
    rfl

private def activeResult (host : Host) (callback : Option ChainCall.Provider) (ord : Option Nat)
    (stateSel startSel stop packed : UInt8) (state : Bytes) : ReleaseMachine.Op (Option Bytes) := do
  guard (stateSel = ChainInputs.rules.witness ∨ state.length ≤ ChainInputs.rules.inlineLimit)
  let first ← activeFirst ord startSel
  ChainTail.result host callback ord state first stop packed

private def runResult (host : Host) (callback : Option ChainCall.Provider) (ord : Option Nat)
    (stateSel startSel stop packed : UInt8) (state : Bytes) :
    {a : Action ctx (activeResult host callback ord stateSel startSel stop packed state) //
      Preserves a.run} := by
  unfold activeResult
  apply readBind (guardAction _) (preserves_guard _); intro _
  apply readBind (firstRead ord startSel).val (firstRead ord startSel).property; intro first
  exact ChainTail.run host callback ord state first stop packed

attribute [local irreducible] Price.chain Price.chainBlocks RegScript.Compute.chain

private def finishSpec (host : Host) (ord : Option Nat) (dst : Nat) (state : Bytes)
    (stop packed : UInt8) (first : Nat) : ReleaseMachine.Op Unit := do
  let width := 1 + packed.toNat / 32
  let size := 1 + packed.toNat % 32
  let parts ← ReleaseMachine.segments ord
  let pre := parts.flatten.length
  guard (parts.length ≤ 62 ∧ pre + width + size ≤ 1024 ∧ state.length = size ∧ first ≤ stop.toNat)
  let rounds := stop.toNat - first
  ReleaseMachine.debit (RegScript.Compute.chain pre parts.length width size rounds)
  let digest ← liftM (ReleaseHashRounds.chain false host.context parts width size first stop.toNat state)
  ReleaseMachine.hashCount rounds (rounds * blocks (pre + width + size))
  ReleaseMachine.write dst digest

private theorem finish_eq (host : Host) (callback : Option ChainCall.Provider)
    (agrees : ChainCall.Agrees host.context callback) (ord : Option Nat) (dst : Nat)
    (state : Bytes) (stop packed : UInt8) (first : Nat) :
    finishSpec host ord dst state stop packed first = (do
      let out ← ChainTail.result host callback ord state first stop packed
      ReleaseMachine.write dst (out.getD state)) := by
  rw [← ChainTail.result_eq _ _ agrees]
  simp only [finishSpec,HashChain.counter_eq,HashChain.size_eq,HashChain.layout,
    HashVector.total_eq,ReleaseHashRounds.chain_eq]
  apply bind_same; intro parts
  unfold guard
  split
  · rename_i ok
    have rounds : stop.toNat - first ≤ 255 := by have := stop.toNat_lt; omega
    rw [Price.chain_eq _ _ _ _ _ _ ok.2.1 ok.1 rounds, Price.chainBlocks_eq _ _ _ rounds ok.2.1]
  · rfl

private theorem bind_failure (f : ReleaseMachine.Op α) :
    ((f >>= fun _ => failure) : ReleaseMachine.Op Unit) = failure := by
  funext s
  change ((f s).bind fun _ => none) = none
  cases f s <;> rfl

/-- The handler rejects an oversized resident state before reading the
digit or prefix. On that path the final equality with the encoded size
would have failed for every possible digit and prefix. -/
private theorem resultForState (host : Host) (callback : Option ChainCall.Provider)
    (agrees : ChainCall.Agrees host.context callback) (ord : Option Nat) (dst : Nat)
    (stateSel startSel stop packed : UInt8) (state : Bytes) :
    (do
      let start ← Extensions.chainStart ord startSel
      ReleaseMachine.withIndex false start (finishSpec host ord dst state stop packed)) =
    (do
      let out ← activeResult host callback ord stateSel startSel stop packed state
      ReleaseMachine.write dst (out.getD state)) := by
  rw [withStart]
  simp only [activeResult,bind_assoc]
  by_cases allowed : stateSel = ChainInputs.rules.witness ∨ state.length ≤ ChainInputs.rules.inlineLimit
  · simp only [guard,if_pos allowed,pure_bind]
    apply bind_same; intro first
    exact finish_eq _ _ agrees _ _ _ _ _ _
  · have wrong : state.length ≠ 1 + packed.toNat % 32 := by
      rw [ChainInputs.layout] at allowed
      simp only [not_or] at allowed
      omega
    have bad : finishSpec host ord dst state stop packed = fun _ => failure := by
      funext first
      simp only [finishSpec,wrong,false_and,and_false,guard,↓reduceIte]
      exact bind_failure _
    rw [bad,bind_failure]
    simp only [guard,if_neg allowed]
    rfl

theorem activeChain_result (host : Host) (callback : Option ChainCall.Provider)
    (agrees : ChainCall.Agrees host.context callback) (ord : Option Nat) (dst : Nat) :
    Extensions.chain host ord dst = (do
      let stateSel ← ReleaseMachine.codeByte
      let startSel ← ReleaseMachine.codeByte
      let stop ← ReleaseMachine.codeByte
      let packed ← ReleaseMachine.codeByte
      let state ← activeState ord stateSel packed
      let out ← activeResult host callback ord stateSel startSel stop packed state
      ReleaseMachine.write dst (out.getD state)) := by
  unfold Extensions.chain
  apply bind_same; intro stateSel
  apply bind_same; intro startSel
  apply bind_same; intro stop
  apply bind_same; intro packed
  simp only [activeState,ChainInputs.layout,
    show packed.toNat &&& 31 = packed.toNat % 32 from Nat.and_two_pow_sub_one_eq_mod _ 5]
  split <;> apply bind_same <;> intro state <;>
    exact resultForState host callback agrees ord dst stateSel startSel stop packed state

/-- The selected span remains live until the zero-round forward or the
digest write. A witness draw and the prefix debit also occur at zero rounds. -/
def activeChain (host : Host) (callback : Option ChainCall.Provider)
    (agrees : ChainCall.Agrees host.context callback) (ord : Option Nat) (dst : Nat) :
    Action ctx (Extensions.chain host ord dst) := by
  rw [activeChain_result _ _ agrees]
  apply bindAction codeByte; intro stateSel
  apply bindAction codeByte; intro startSel
  apply bindAction codeByte; intro stop
  apply bindAction codeByte; intro packed
  exact (stateInput ord stateSel packed).writeResult
    (fun v => (runResult host callback ord stateSel startSel stop packed v).val)
    (fun v => (runResult host callback ord stateSel startSel stop packed v).property) dst

end RegScript.CSource.Physical
