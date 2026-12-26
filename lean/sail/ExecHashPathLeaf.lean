import ExecHashPathState
import ExecHashPathAddress
import ExecHashPathAdvance
import ExecHashPathDigest

/-! The optional PATH leaf consumes the original four descriptors.
  A successful call publishes its truncated output before testing depth.
  Without a leaf, the original node remains live even at zero depth. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start fuel index width size depth leaf p q sib table : Nat}
  {pre node siblings : Bytes} {svc : Link.Services}

def PathLeafResult (text : List Nat) (domain : Nat → Prop) (v : Registers)
    (pc start : Nat) (m : RAM) (width size depth index leaf : Nat) :
    Option Bytes → Cpu → Prop
  | none, back => ∃ a, PathSaved v a m ∧ PolicyOp.Answer text domain back v pc a false
  | some xs, back =>
    ∃ a t n, PathCurrent domain v m a width size xs ∧
      PathLive domain v t pc a index width size depth ∧
      (leaf = 0 ∧ a = m ∨ readLE a 8 (base v+120) = base v+48) ∧
      Link.AtPC text domain back n (if depth = 0 then start+450 else start+367) t a

private theorem zeroHeight (stack : Stack domain v pc) (high : width ≤ 8)
    (zero : readLE m 8 (base v+88) = 0) :
    SourceOp.Borrow domain m (base v+88) (VM.bigEndian 0 width) := by
  have digit {n p j : Nat} (word : readLE m n p = 0) (small : j < n) :
      readLE m 1 (p+j) = 0 := by
    induction n generalizing p j with
    | zero => omega
    | succ n ih =>
      rw [readLE] at word
      cases j with
      | zero =>
        simp only [Nat.add_zero, readLE]
        omega
      | succ j =>
        rw [show p+j.succ = p+1+j by omega]
        exact ih (by omega) (by omega)
  have := stack.top
  have := stack.fits 2
  have len : (VM.bigEndian 0 width).length = width := by simp [VM.bigEndian]
  refine ⟨by omega, fun i lo hi => stack.mapped i (by omega) (by omega), ?_⟩
  intro i byte found
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp found
  rw [← eq, digit zero (by omega)]
  simp [VM.bigEndian, Nat.shiftRight_eq_div_pow]

private theorem PathLive.held (before : PathLive domain v w pc m index width size depth)
    (frame : Frame domain v t pc a)
    (same : ∀ i, i ≠ 1 → i ≠ 22 → volatile i = false → t i = w i) :
    PathLive domain v t pc a index width size depth :=
  ⟨frame, (same 9 (by decide) (by decide) rfl).trans before.machine,
    (same 8 (by decide) (by decide) rfl).trans before.dst,
    (same 18 (by decide) (by decide) rfl).trans before.len,
    (same 19 (by decide) (by decide) rfl).trans before.idx,
    (same 20 (by decide) (by decide) rfl).trans before.levels,
    (same 21 (by decide) (by decide) rfl).trans before.high⟩

private theorem leafSpan
    (stack : Stack domain v pc) (high : width ≤ 8)
    (header : PathHeader v m p pre.length q sib width size depth leaf)
    (current : PathCurrent domain v m m width size node)
    (same : ∀ j, j < base v+80 ∨ base v+80+width ≤ j → a j = m j) :
    PathSpan domain v a 232 node := by
  obtain ⟨ptr, address, _, value, away⟩ := current.node
  have eq : ptr = q := address.symm.trans header.node
  rw [eq] at value away
  have := stack.top
  refine ⟨q, (read_same _ _ (fun i lo hi => same i (by omega))).trans header.nodePtr,
    (read_same _ _ (fun i lo hi => same i (by omega))).trans (header.nodeLen.trans current.len.symm),
    value.keep (fun i lo hi => same i (by omega)), ?_⟩
  exact Or.imp (fun h => by omega) (fun h => .inl (by omega)) away

private theorem PathStartCode.skip (code : PathStartCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+366) w m)
    (live : PathLive domain v w pc m index width size depth) :
    Link.AtPC text domain s (fuel+1) (if depth = 0 then start+450 else start+367) w m := by
  apply hit.then_segment image (by decide)
  rw [code.depth, live.levels]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem PathStartCode.runLeaf (code : PathStartCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (addressCode : PathAddressCode (loadLinked text 0) start)
    (digest : PathDigestCode (loadLinked text 0) start)
    (loop : PathLoopCode (loadLinked text 0) start) (image : Link.Image text)
    (data : PathData domain svc v pc table m pre siblings p sib width size depth)
    (header : PathHeader v m p pre.length q sib width size depth leaf)
    (current : PathCurrent domain v m m width size node)
    (live : PathLive domain v w pc m index width size depth)
    (dst : w 11 = base v+80)
    (hit : Link.AtPC text domain s fuel (if leaf = 0 then start+366 else start+425) w m)
    (fits : index < 2^64) (_single : leaf ≤ 1) :
    Link.ThroughServices text domain svc
      (PathLeafResult text domain v pc start m width size depth index leaf
        (if leaf = 0 then some node else VM.hashN svc.context size
          [pre,VM.bigEndian 0 width,VM.bigEndian index width,node].flatten)) s := by
  by_cases skip : leaf = 0
  · rw [if_pos skip] at hit ⊢
    exact .done ⟨_, _, _, current, live, .inl ⟨skip,rfl⟩, code.skip image hit live⟩
  rw [if_neg skip] at hit ⊢
  obtain ⟨_, u, a, frame, regs, same, addr, call⟩ :=
    addressCode.leaf image hit live.toFrame dst live.high live.idx data.low data.high fits
  have addressed := live.held frame (fun i _ _ quiet =>
    regs i (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      (by rintro rfl; contradiction))
  have high := data.high
  have bound := data.bound
  have saved : PathSaved v a m := by
    intro i low mid out spans
    exact same i (by omega)
  have level := (zeroHeight live.stack high header.zero).keep (a := a)
    (fun i lo hi => same i (by omega))
  have input := (data.prefix saved level addr).leaf live.stack
    (leafSpan live.stack high header current same)
  obtain ⟨field, context, target⟩ := data.request saved
  let parts := [pre,VM.bigEndian 0 width,VM.bigEndian index width,node]
  have run := digest.leaf.invoke (parts := parts) (svc := svc) layout image call frame
    addressed.machine addressed.len bound rfl data.machine data.fits field data.slots
    data.room context target input
  let reply := svc.context.sha256 parts.flatten
  have verdict : VM.hashN svc.context size parts.flatten =
      if reply.length = 32 then some (reply.take size) else none := by
    simp only [VM.hashN, guard, beq_iff_eq, reply]
    split <;> rfl
  rw [verdict]
  apply run.map
  rintro back ⟨z, changes, result⟩
  have kept : PathSaved v z m := by
    intro i low mid out spans
    exact (changes i (by omega) out).trans (saved i low mid out spans)
  by_cases ok : reply.length = 32
  case neg =>
    rw [if_neg ok] at result ⊢
    exact ⟨z, kept, result⟩
  rw [if_pos ok] at result ⊢
  obtain ⟨r, next, held, pointer, value, ready, covered⟩ := result
  have restored := addressed.held next held
  obtain ⟨published, step⟩ := loop.afterLeaf image ready covered restored pointer
  have counter := current.counter.keep (a := z) (fun i lo hi =>
    (changes i (by omega) (by omega)).trans (same i (by omega)))
  have fresh := PathCurrent.publish data kept counter ok value
  refine ⟨_, _, 3, fresh, published, .inr (pathPublish.words live.stack bound z).1, ?_⟩
  simpa only [ne_eq, ite_not] using step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
