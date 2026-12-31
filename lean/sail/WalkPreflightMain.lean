import WalkPreflightInit

/-! Enter the main scan from the two stack loads. No initial contents
  of the walk state or the return register are assumed. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t : Registers} {pc p start d addr : Nat}
  {m a z : RAM} {wire : List UInt8} {st : State} {s : Cpu}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}
variable {site fuel : Nat} {u r : Registers} {result : Wire.PreflightResult}

def initialRegs (w : Registers) (p n : Nat) := put (put (put w 10 p) 11 n) 9 3

structure Main (code : List Insn) (site start : Nat) : Prop extends MainLoop code site start where
  init : ∀ op w, runSegment code op 9 (site-9) w =
    .read 8 (op.plus (w 2) 8) fun p =>
    .read 8 (op.plus (w 2) 16) fun n =>
    initTrace op (w 20) p n 0
      (.tail (address site) (put (put (put w 10 p) 11 n) 9 (op.plus 0 3)))

structure MainArgs (domain : Nat → Prop) (v r : Registers) (m : RAM) (p n : Nat) : Prop
    extends CallerRegs v r where
  base : r 20+832 = v 12
  data : Mapped domain 8 (r 2+8)
  size : Mapped domain 8 (r 2+16)
  pointer : readLE m 8 (r 2+8) = p
  length : readLE m 8 (r 2+16) = n

theorem MainArgs.staged {n : Nat} (h : MainArgs domain v r m p n) :
    CallerRegs v (initialRegs r p n) := by
  refine ⟨?_, h.sp, h.machine, h.state⟩
  intro i
  have ptr : p < 2^64 := h.pointer ▸ read_fits m 8 _
  have len : n < 2^64 := h.length ▸ read_fits m 8 _
  unfold initialRegs put
  split
  · decide
  split
  · exact len
  split
  · exact ptr
  exact h.fits i

theorem Main.initScan (code : Main (loadLinked text 0) site start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site-9) r m)
    (stack : Stack domain v) (h : MainArgs domain v r m p wire.length) :
    Link.AtPC text domain s (fuel+9) site (initialRegs r p wire.length)
      (initReader v m p wire.length 0) := by
  have := stack.room
  have := h.state
  have := h.sp
  apply hit.then_segment image (by decide)
  rw [code.init, show rv.plus (r 2) 8 = r 2+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (r 2) 16 = r 2+16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load h.data h.pointer (Link.Reaches.load h.size h.length ?_)
  exact initTrace.stores stack h.base (by decide) (Link.Reaches.tail _ _ _ _)

def MainResult (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v r : Registers) (m : RAM) (site : Nat) (result : Wire.PreflightResult) : Prop :=
  ∃ cost t z, Link.AtPC text domain s cost (exitPC site result) t z ∧
    Restores (put r 9 3) t ∧ Scratch v z m ∧ t 10 = statusCode result

theorem Main.preflight (code : Main (loadLinked text 0) site start)
    (scanner : Code text bytes addr start)
    (hit : Link.AtPC text domain s fuel (site-9) r m)
    (h : MainArgs domain v r m p wire.length) (src : Source domain v p addr bytes wire m)
    (data : Contents domain v m d p dir none) :
    MainResult text domain s v r m site
      (ReleaseRange.status (ReleaseControl.scan dir none wire Extensions.reader).status) := by
  have first := code.initScan scanner.headers.image hit src.state h
  have fits : p < 2^64 := h.pointer ▸ read_fits m 8 _
  obtain ⟨cost, t, z, done, saved, change, value⟩ :=
    code.scan scanner h.staged rfl (initReader.input src fits)
      (initReader.directory data (by decide) (by simp)) first (initReader.state src.bound)
  refine ⟨cost, t, z, done, ?_, initReader.scratch.after change, value⟩
  intro i ne quiet
  have free : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
  rw [saved i ne quiet]
  simp only [initialRegs, put, free, ↓reduceIte]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
