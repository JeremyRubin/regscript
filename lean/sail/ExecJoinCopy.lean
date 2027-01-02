import ExecJoinRead

/-! Copy one nonempty span to the end of the accumulated output.
  Sources may alias each other. Only the destination must be disjoint. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Join

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {text : List Nat} {pc start writer fuel i n total : Nat} {work : Work}
  {x pre : Bytes} {xs : List Bytes}

variable {off p : Nat} {tag : UInt8}

structure Loop (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (tag : UInt8) (i total off : Nat) : Prop extends Live domain v w pc m tag where
  size : w 18 = total
  index : w 21 = i
  offset : w 22 = off
  cursor : w 23 = base v+1248+16 * i
  output : w 24 = base v+192

theorem Loop.set (loop : Loop domain v w pc m tag i total off) (j val : Nat)
    (ok : volatile j = true ∨ j = 1) :
    Loop domain v (put w j val) pc m tag i total off := by
  refine ⟨loop.toLive.set j val (ok.imp_right Or.inl), (if_neg ?_).trans loop.size,
    (if_neg ?_).trans loop.index, (if_neg ?_).trans loop.offset,
    (if_neg ?_).trans loop.cursor, (if_neg ?_).trans loop.output⟩ <;>
    rintro rfl <;> simp [volatile] at ok

def Outside (v : Registers) (a m : RAM) :=
  ∀ k, k < base v+192 ∨ base v+712 ≤ k → a k = m k

theorem Loop.host (loop : Loop domain v w pc m tag i total off)
    (regs : Restores w t) (keep : Outside v a m) : Loop domain v t pc a tag i total off := by
  have saved : Preserved (put w 1 (t 1)) t := by
    intro j quiet
    by_cases eq : j = 1
    · subst j; rfl
    exact (regs j eq quiet).trans (if_neg eq).symm
  have frame := (loop.set 1 (t 1) (by decide)).toLive.saved saved (a := a)
    (fun k lo hi => keep k (by omega))
  exact ⟨frame, (regs 18 (by decide) rfl).trans loop.size,
    (regs 21 (by decide) rfl).trans loop.index, (regs 22 (by decide) rfl).trans loop.offset,
    (regs 23 (by decide) rfl).trans loop.cursor, (regs 24 (by decide) rfl).trans loop.output⟩

private theorem copied (stack : Stack domain v pc) (mapped : Mapped domain 3904 (base v))
    (prior : SourceOp.Borrow domain m (base v+192) pre) (src : SourceOp.Borrow domain m p x)
    (fits : pre.length+x.length ≤ 520) :
    SourceOp.Borrow domain (Link.moveBytes m (base v+192+pre.length) p x.length)
      (base v+192) (pre++x) := by
  have := stack.top
  have := stack.fits 2
  refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [List.length_append]
    exact fun k lo hi => mapped k (by omega) (by omega)
  intro j b found
  by_cases inside : j < pre.length
  · rw [List.getElem?_append_left inside] at found
    rw [readLE, Link.moveBytes, if_neg (by omega)]
    exact prior.bytes _ _ found
  rw [List.getElem?_append_right (by omega)] at found
  have live := (List.getElem?_eq_some_iff.mp found).choose
  rw [show base v+192+j = base v+192+pre.length+(j-pre.length) by omega, readLE,
    Link.moveBytes.read _ live]
  exact src.bytes _ _ found

def Copied (text : List Nat) (domain : Nat → Prop) (v : Registers)
    (pc start : Nat) (m : RAM) (tag : UInt8) (i n total : Nat) (pre x : Bytes) (back : Cpu) :=
  ∃ t a k, Loop domain v t pc a tag i total pre.length ∧ t 10 = n ∧ t 11 = x.length ∧
    Outside v a m ∧ SourceOp.Borrow domain a (base v+192) (pre++x) ∧
    Link.AtPC text domain back k (start+204) t a

theorem Code.copySpan (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+198) w m)
    (loop : Loop domain v w pc m tag i total pre.length)
    (mapped : Mapped domain 3904 (base v)) (bound : i < 64)
    (size : w 12 = x.length) (len : readLE m 8 (base v+1248+16 * i) = x.length)
    (count : readLE m 8 (base v+3288) = n)
    (ptr : readLE m 8 (base v+1240+16 * i) = p)
    (prior : SourceOp.Borrow domain m (base v+192) pre) (src : SourceOp.Borrow domain m p x)
    (away : p+x.length ≤ base v ∨ v 2 ≤ p) (fits : pre.length+x.length ≤ 520) :
    Link.ThroughMemory text domain (Copied text domain v pc start m tag i n total pre x) s := by
  have := loop.stack.top
  have := loop.stack.fits 2
  have := src.room
  let t := put (put w 11 p) 10 (rv.plus (w 24) (w 22))
  have prep : Link.AtPC text domain s (fuel+2) (start+200) t m := by
    apply hit.then_segment image (by decide)
    have prev : rv.plus (base v+1248+16 * i) (2^64-8) = base v+1240+16 * i := by
      simp only [rv, add]; omega
    rw [code.copy, loop.cursor, prev]
    exact Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega))
      ptr (Link.Reaches.tail _ _ _ _)
  let u := put t 1 (address (start+202))
  have call : Link.AtPC text domain s (fuel+2+2) 49152 u m :=
    prep.then_tail image (by decide) (Replay.direct_call code.memcpy _)
  have held : Loop domain v u pc m tag i total pre.length := by
    unfold u t
    iterate 3 refine Loop.set ?_ _ _ (by decide)
    exact loop
  have dest : u 10 = base v+192+pre.length := by
    change rv.plus (w 24) (w 22) = _
    rw [loop.output, loop.offset]; exact Nat.mod_eq_of_lt (by omega)
  have source : u 11 = p := rfl
  have length : u 12 = x.length := size
  have abi : Link.CopyCall domain u (start+202) := by
    refine ⟨⟨rfl, by omega, fun k lo hi => mapped k (by omega) (by omega),
      by omega, fun k lo hi => src.mapped k (by omega) (by omega)⟩, by omega⟩
  refine .copy call abi ?_
  intro back r ready cover regs
  rw [dest, source, length] at cover
  let a := Link.moveBytes m (base v+192+pre.length) p x.length
  have keep : Outside v a m := fun k outside => if_neg (by omega)
  have after := held.host regs keep
  have next : Link.AtPC text domain back 2 (start+204) (put (put r 11 x.length) 10 n) a := by
    apply image.segment (by decide) ready cover
    rw [code.resume, after.cursor, after.table,
      show rv.plus (base v+1248+16 * i) 0 = base v+1248+16 * i from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v+3288) 0 = base v+3288 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega))
      ((read_same _ _ (fun k lo hi => keep k (by omega))).trans len) ?_
    exact Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega))
      ((read_same _ _ (fun k lo hi => keep k (by omega))).trans count) (Link.Reaches.tail _ _ _ _)
  exact .done ⟨_, a, _, (after.set 11 _ (by decide)).set 10 _ (by decide), rfl, rfl, keep,
    copied loop.stack mapped prior src fits, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Join
