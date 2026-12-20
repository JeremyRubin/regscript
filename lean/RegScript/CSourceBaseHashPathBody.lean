import RegScript.CSourceBaseHashPathReference
import RegScript.CSourcePolicyExecCursor

namespace RegScript.CSource.HashExec.PathBody
open VM MixedExec PolicyExec

private def firstNode (ctx : Context) (mem : CellWrite.Memory σ) (pre : Bytes)
    (width n : Nat) (index : UInt64) (leaf : Bool) (v : Operand.Borrow) :=
  if leaf then
    (digestN ctx [pre,(List.replicate 8 (0 : UInt8)).take width,PathRounds.address width index,v.bytes mem] n).map
      fun out => Operand.Borrow.array out 0 out.length
  else some v

private theorem first_eq (ctx : Context) (mem : CellWrite.Memory σ) (pre : Bytes)
    (width n : Nat) (index : UInt64) (leaf : Bool) (v : Operand.Borrow)
    (valid : v.valid mem) (fits : width ≤ 8) :
    Option.Rel (fun value bs => value.valid mem ∧ value.bytes mem = bs)
      (firstNode ctx mem pre width n index leaf v) (leafHash ctx pre width n index.toNat leaf (v.bytes mem)) := by
  cases leaf with
  | false => exact .some ⟨valid,rfl⟩
  | true =>
    have zeros : (List.replicate 8 (0 : UInt8)).take width = bigEndian 0 width := by
      rw [List.take_replicate, Nat.min_eq_left fits]
      simp [bigEndian, List.map_const']
    simp only [firstNode, leafHash, ↓reduceIte, digestN_eq, zeros, PathRounds.address_eq,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    cases hashN ctx n _ with
    | none => exact .none
    | some bs => exact .some ⟨by simp [Operand.Borrow.valid], by simp [Operand.Borrow.bytes]⟩

private def finish (e : Env σ) (s : State σ) (dst : Nat) (pre sibs : Bytes)
    (width n : Nat) (index : UInt64) (d : Nat) (leaf : Bool) (v : Operand.Borrow) := do
  let initial ← firstNode e.ctx s.cells.memory pre width n index leaf v
  if d = 0 then writeBorrow e s dst initial else
    let root ← PathRounds.run e.ctx pre width n 0 index.toNat d sibs (initial.bytes s.cells.memory)
    writeBytes e s dst root

private theorem finish_eq (e : Env σ) (s : State σ) (dst : Nat) (pre sibs : Bytes)
    (width n : Nat) (index : UInt64) (d : Nat) (leaf : Bool) (v : Operand.Borrow)
    (live : v.valid s.cells.memory) {max budget : Nat} (good : Valid e s max budget) (fits : width ≤ 8) :
    Option.Rel (Post e (s.code.unread e.program) max budget)
      (finish e s dst pre sibs width n index d leaf v)
      (finishVM e.ctx (view e s) dst pre sibs width n index.toNat d leaf (v.bytes s.cells.memory)) := by
  apply relBind (first_eq e.ctx s.cells.memory pre width n index leaf v live fits)
  intro initial bs h
  cases d with
  | zero => rw [← h.2]; exact writeBorrow_eq e s dst initial good h.1
  | succ d =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, h.2]
    cases PathRounds.run e.ctx pre width n 0 index.toNat (d+1) sibs bs with
    | none => exact .none
    | some output => exact writeBytes_eq e s dst output good

/-- After the three control bytes, C selects the node, reads the entire
sibling span, then charges work and starts the digest loop. -/
def body (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat)
    (pre : Operand.Borrow) (index : UInt64) (mode packed sel : UInt8) := do
  let width := counterWidth packed
  let n := nodeSize packed
  let d := PathInput.depth mode
  let f := PathInput.leaf mode
  guard (PathInput.indexFits index width)
  let (v,r) ← PathInput.node e s ord sel n
  guard (borrowLen v == n)
  let (siblings,stream) ← PolicyRead.payload r e.witness (d*n)
  let parent := borrowLen pre + 2*width + 2*n
  guard (parent ≤ HashPath.rules.input.capacity)
  let work ← pay (PathInput.cost e.abi parent n d f) s.work
  finish e {s with stream,work} dst (pre.bytes s.cells.memory) siblings width n index d (f != 0) v

theorem body_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat)
    (pre : Operand.Borrow) (index : UInt64) (mode packed sel : UInt8)
    (valid : pre.valid s.cells.memory) {max budget : Nat} (good : Valid e s max budget) (small : budget < 2^32) :
    Option.Rel (Post e (s.code.unread e.program) max budget) (body e s ord dst pre index mode packed sel)
      (reference e.abi e.ctx (view e s) (ord.map UInt8.toNat) dst (pre.bytes s.cells.memory) index mode packed sel) := by
  have wf : counterWidth packed ≤ 8 := by rw [width_eq]; have := packed.toNat_lt; omega
  unfold body reference
  dsimp only
  by_cases indexOK : PathInput.indexFits index (counterWidth packed)
  · simp only [guard, indexOK, ↓reduceIte, pure, bind, Option.bind_some]
    apply relBind (PathInput.node_eq e s ord sel _ good)
    rintro ⟨v,r⟩ ⟨bs,stream⟩ ⟨iv,ex,live,suffix⟩
    dsimp only at iv ex live suffix
    rw [borrowLen_eq iv, ex, borrowLen_eq valid]
    by_cases size : bs.length = nodeSize packed
    · simp only [size, beq_self_eq_true, ↓reduceIte, Option.bind_some,
        PolicyRead.payload_step live, suffix]
      by_cases room : PathInput.depth mode * nodeSize packed ≤ stream.length
      · simp only [room, ↓reduceIte, Option.bind_some]
        by_cases cap : (pre.bytes s.cells.memory).length + 2*counterWidth packed + 2*nodeSize packed ≤ HashPath.rules.input.capacity
        · simp only [cap, ↓reduceIte, Option.bind_some]
          apply relBind (pay_eq e s _ good small)
          intro w vm h
          let after := r.skip (PathInput.depth mode * nodeSize packed)
          have within := Reader.unread_length live
          rw [suffix] at within
          have fresh := Reader.skip_live live (n := PathInput.depth mode * nodeSize packed) (by omega)
          have rest : after.unread e.witness = stream.drop (PathInput.depth mode * nodeSize packed) := by
            rw [Reader.unread_skip, suffix]
          have ready : Valid e {s with stream := after, work := w} max budget :=
            ⟨h.1.1, fresh, h.1.2.2⟩
          have vmView : view e {s with stream := after, work := w} =
              {vm with stream := stream.drop (PathInput.depth mode * nodeSize packed)} := by
            simp [← h.2, view, BaseExec.machine, Native.Store.view, rest]
          rw [← vmView, ← ex]
          exact finish_eq e {s with stream := after, work := w} dst _ _ _ _ index _ _ v iv ready wf
        · simp [cap, failure, Alternative.failure]
      · simp [room, failure, Alternative.failure]
    · simp [size, failure, Alternative.failure]
  · simp only [guard, if_neg indexOK, bind, failure, Option.bind_none]
    exact .none

private theorem keepsFinish (e : Env σ) (s : State σ) (dst : Nat) (pre sibs : Bytes)
    (width n : Nat) (index : UInt64) (d : Nat) (leaf : Bool) (v : Operand.Borrow) :
    KeepsSpan s (finish e s dst pre sibs width n index d leaf v) := by
  apply keepBind
  intro initial
  split
  · apply keepsWrite
  · exact keepBind _ _ fun _ => keepsWrite _ _ _ _

theorem keepsBody (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat)
    (pre : Operand.Borrow) (index : UInt64) (mode packed sel : UInt8) :
    KeepsSpan s (body e s ord dst pre index mode packed sel) := by
  unfold body
  dsimp only
  apply keepBind
  intro _
  apply keepBind
  rintro ⟨v,r⟩
  apply keepBind
  intro _
  apply keepBind
  rintro ⟨sibs,stream⟩
  apply keepBind
  intro _
  apply keepBind
  intro work
  exact keepsFinish e {s with stream, work} _ _ _ _ _ _ _ _ _

end RegScript.CSource.HashExec.PathBody
