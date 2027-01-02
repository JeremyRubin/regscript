import ExecPolicyByteBinaryTail

/-! Once the common prefix has been written the linked code either
  proceeds directly to the writer or calls memset or memcpy. Across
  both calls x18 holds the output length in place of the opcode. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

variable {domain : Nat → Prop} {v w r : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel i j : Nat} {xs ys out : Bytes} {kind : Kind}

private theorem Ready.tailArgs (ready : Ready domain v w pc m i j xs ys)
    (common : w 12 = min xs.length ys.length) :
    rv.plus (rv.plus (w 2) 16) (w 12) = base v+16+min xs.length ys.length ∧
    rv.minus (w 13) (w 12) = max xs.length ys.length - min xs.length ys.length ∧
    rv.plus (w 13) 0 = max xs.length ys.length := by
  have := ready.stack.top
  have := ready.stack.fits 2
  have := ready.bound
  rw [ready.sp, common, ready.size,
    show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
  refine ⟨Nat.mod_eq_of_lt (by omega), ?_, Nat.mod_eq_of_lt (by omega)⟩
  change (max xs.length ys.length + 2^64 - min xs.length ys.length) % 2^64 = _
  omega

private theorem Prefix.resume (pre : Prefix v m a out out.length)
    (held : Frame domain v w pc m) (machine : w 8 = v 10) (dest : w 9 = v 13)
    (len : w 18 = out.length) (regs : Restores w r)
    (hit : Link.AtPC text domain s fuel (policy+755) (put r 13 (rv.plus (r 18) 0)) a) :
    Done text domain s v pc policy m out := by
  have frame : Frame domain v r pc a := by
    refine ⟨held.stack, (regs 2 (by decide) rfl).trans held.sp, ?_, ?_⟩
    · intro k quiet sp outside
      exact (regs k (by rintro rfl; exact outside (by decide)) quiet).trans
        (held.fixed k quiet sp outside)
    intro x mem
    have := slots.inside x mem
    exact (read_same _ _ (fun q lo hi => pre.same q (by omega))).trans (held.stored x mem)
  refine pre.done (frame.put 13 _ (by decide)) ((regs 8 (by decide) rfl).trans machine)
    ((regs 9 (by decide) rfl).trans dest) ?_ hit
  change rv.plus (r 18) 0 = _
  rw [regs 18 (by decide) rfl, len]
  have := pre.bound
  exact Nat.mod_eq_of_lt (by omega)

private theorem suffixFill {u : Registers} {k n : Nat}
    (stack : Stack domain v pc) (link : u 1 = address policy)
    (target : u 10 = base v+16+k) (count : u 12 = n-k)
    (fit : k ≤ 520) (bound : n ≤ 520) : Link.FillCall domain u policy := by
  have := stack.top
  have := stack.fits 2
  exact ⟨link, by omega, fun q lo hi => stack.mapped q (by omega) (by omega)⟩

private theorem suffixCopy {u : Registers} {k p : Nat}
    (stack : Stack domain v pc) (link : u 1 = address policy)
    (target : u 10 = base v+16+k) (source : u 11 = p+k) (count : u 12 = out.length-k)
    (span : SourceOp.Borrow domain a p out) (safe : Safe v p out)
    (fit : k < out.length) (bound : out.length ≤ 520) : Link.CopyCall domain u policy := by
  have := span.room
  have := safe (by omega)
  obtain ⟨_, room, mapped⟩ := suffixFill stack link target count (by omega) bound
  exact ⟨⟨link, room, mapped, by omega, fun q lo hi => span.mapped q (by omega) (by omega)⟩,
    by omega⟩

-- Project registers with an abstract ALU to keep symbolic 64-bit
-- subtraction out of kernel reduction.
private theorem fillRegs (op : Alu) (w : Registers) (link : Nat) :
    let u := put (fillArgs op w) 1 link
    u 8 = w 8 ∧ u 9 = w 9 ∧ u 10 = op.plus (op.plus (w 2) 16) (w 12) ∧
      u 11 = op.plus 0 0 ∧ u 12 = op.minus (w 13) (w 12) ∧ u 18 = op.plus (w 13) 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem copyRegs (op : Alu) (w : Registers) (p link : Nat) :
    let u := put (copyArgs op w p) 1 link
    u 8 = w 8 ∧ u 9 = w 9 ∧ u 10 = op.plus (op.plus (w 2) 16) (w 12) ∧
      u 11 = op.plus p (w 12) ∧ u 12 = op.minus (w 13) (w 12) ∧ u 18 = op.plus (w 13) 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem BinaryCode.zeroTail (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+703) w a)
    (ready : Ready domain v w pc m i j xs ys) (common : w 12 = min xs.length ys.length)
    (pre : Prefix v m a (Kind.and.output xs ys) (min xs.length ys.length)) :
    Link.ThroughMemory text domain
      (fun back => Done text domain back v pc policy m (Kind.and.output xs ys)) s := by
  let u := put (fillArgs rv w) 1 (address (policy+710))
  have call : Link.AtPC text domain s (fuel+5+2) 49153 u a :=
    (hit.then_tail image (k := 5) (by decide) (code.fill rv _)).then_tail image
      (by decide) (Replay.direct_call code.memset _)
  have held : Frame domain v u pc m := by
    unfold u fillArgs
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact ready.toFrame
  obtain ⟨reg8, reg9, reg10, reg11, reg12, reg18⟩ := fillRegs rv w (address (policy+710))
  obtain ⟨dst, len, size⟩ := ready.tailArgs common
  have target : u 10 = base v+16+min xs.length ys.length := reg10.trans dst
  have count : u 12 = max xs.length ys.length - min xs.length ys.length := reg12.trans len
  have zero : u 11 = 0 := reg11
  have abi : Link.FillCall domain u (policy+710) :=
    suffixFill ready.stack rfl target count pre.bound ready.bound
  refine .fill call abi ?_
  intro back r start cover regs
  rw [target, zero, count] at cover
  have resume : Link.AtPC text domain back 1 (policy+754) r
      (Link.fillBytes a (base v+16+min xs.length ys.length) 0
        (max xs.length ys.length - min xs.length ys.length)) := by
    apply image.segment (by decide) start cover
    rw [code.filled]
    exact Link.Reaches.tail _ _ _ _
  have length : u 18 = (Kind.and.output xs ys).length := by
    rw [output_length, if_pos (show Kind.and.binary = true from rfl)]
    exact reg18.trans size
  have machine : u 8 = v 10 := reg8.trans ready.machine
  have dest : u 9 = v 13 := reg9.trans ready.dest
  have done := pre.fill ready.bound
  have endPC := resume.then_tail image (k := 1) (by decide) (code.resume rv r)
  apply Link.ThroughMemory.done
  exact Prefix.resume done held machine dest length regs endPC

private theorem BinaryCode.copyTail (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+743) w a)
    (ready : Ready domain v w pc m i j xs ys) (common : w 12 = min xs.length ys.length)
    (pre : Prefix v m a (kind.output xs ys) (min xs.length ys.length))
    (binary : kind.binary = true) (copy : kind ≠ .and)
    (short : min xs.length ys.length < max xs.length ys.length) :
    Link.ThroughMemory text domain
      (fun back => Done text domain back v pc policy m (kind.output xs ys)) s := by
  obtain ⟨n, t, p, data, keep, limit, hi, lo, ptr, span, safe, length, suffix, step⟩ :=
    code.select image hit ready common pre binary copy
  have := keep.stack.top
  have := keep.stack.fits 2
  have := keep.bound
  have := span.room
  have size : (kind.output xs ys).length = max xs.length ys.length := by
    rw [output_length, if_pos binary]
  let u := put (copyArgs rv t p) 1 (address (policy+754))
  have args : Link.AtPC text domain s (n+6) (policy+752) (copyArgs rv t p) a := by
    apply step.then_segment image (by decide)
    rw [code.copy, show rv.plus (t 14) 0 = t 14 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun q qlo qhi => keep.stack.mapped q (by omega) (by omega))
      ptr (Link.Reaches.tail _ _ _ _)
  have call : Link.AtPC text domain s (n+6+2) 49152 u a :=
    args.then_tail image (by decide) (Replay.direct_call code.memcpy _)
  have held : Frame domain v u pc m := by
    unfold u copyArgs
    iterate 7 refine Frame.put ?_ _ _ (by decide)
    exact keep.toFrame
  obtain ⟨reg8, reg9, reg10, reg11, reg12, reg18⟩ := copyRegs rv t p (address (policy+754))
  obtain ⟨dst, len, total⟩ := keep.tailArgs limit
  have target : u 10 = base v+16+min xs.length ys.length := reg10.trans dst
  have source : u 11 = p+min xs.length ys.length := by
    refine reg11.trans ?_
    rw [limit]
    exact Nat.mod_eq_of_lt (by omega)
  have count : u 12 = (kind.output xs ys).length - min xs.length ys.length := by
    rw [size]
    exact reg12.trans len
  have abi : Link.CopyCall domain u (policy+754) := by
    rw [length] at count
    exact suffixCopy keep.stack rfl target source count span safe (by omega) (by omega)
  refine .copy call abi ?_
  intro back r start cover regs
  rw [target, source, count] at cover
  have machine : u 8 = v 10 := reg8.trans keep.machine
  have dest : u 9 = v 13 := reg9.trans keep.dest
  have savedSize : u 18 = (kind.output xs ys).length := reg18.trans (total.trans size.symm)
  have done := pre.copy (by omega) span suffix
  apply Link.ThroughMemory.done
  refine Prefix.resume (fuel := 1) done held machine dest savedSize regs ?_
  apply image.segment (by decide) start cover
  rw [code.resume]
  exact Link.Reaches.tail _ _ _ _

theorem BinaryCode.run (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+476) w m)
    (ready : Ready domain v w pc m i j xs ys)
    (op : v 12 = kind.code.toNat) (binary : kind.binary = true) :
    Link.ThroughMemory text domain
      (fun back => Done text domain back v pc policy m (kind.output xs ys)) s := by
  obtain ⟨_, _, init, len, enter⟩ := code.dispatch image hit ready op binary
  obtain ⟨_, t, _, live, limit, pre, branch⟩ :=
    (code.path kind binary).run image enter init len binary
  have test := code.equal t
  rw [limit, live.size] at test
  by_cases short : min xs.length ys.length < max xs.length ys.length
  · rw [if_neg (Nat.not_le_of_lt short)] at test
    have next := branch.then_tail image (k := 1) (by decide) test
    have tail := code.tail rv t
    dsimp only at tail
    rw [live.kind, op, show put t 14 (rv.plus 0 38) 14 = 38 from rfl] at tail
    have keep := live.put14 (rv.plus 0 38)
    by_cases mask : kind = .and
    · subst kind
      rw [if_neg (by decide)] at tail
      exact code.zeroTail image (next.then_tail image (k := 2) (by decide) tail) keep limit pre
    rw [if_pos (by cases kind <;> first | contradiction | decide)] at tail
    exact code.copyTail image (next.then_tail image (k := 2) (by decide) tail) keep limit pre
      binary mask short
  rw [if_pos (Nat.le_of_not_lt short)] at test
  have size : (kind.output xs ys).length = max xs.length ys.length := by
    rw [output_length, if_pos binary]
  rw [show min xs.length ys.length = (kind.output xs ys).length by omega] at pre
  exact .done (pre.done (pre.active live.toActive).toFrame live.machine live.dest
    (live.size.trans size.symm) (branch.then_tail image (k := 1) (by decide) test))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
