import SourceCode
import Link.Effects

/-! Both successful source returns store a pointer followed by a
  length. A missing source leaves the destination untouched. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}

structure Args (v : Registers) (pc : Nat) (sel : UInt8) : Prop where
  link : v 1 = address pc
  back : address pc < 2^64
  selector : v 11 = sel.toNat
  machine : v 10+360 ≤ 2^64
  room : v 12+16 ≤ 2^64

def output (v : Registers) (p len : Nat) (m : RAM) :=
  storeLE (storeLE m 8 (v 12) p) 8 (v 12+8) len

theorem output.keep {i : Nat} (away : i < v 12 ∨ v 12+16 ≤ i) :
    output v p len m i = m i := by
  rw [output, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem output.fields (ptr : p < 2^64) (fits : len < 2^64) :
    readLE (output v p len m) 8 (v 12) = p ∧
    readLE (output v p len m) 8 (v 12+8) = len := by
  refine ⟨?_, read_store _ _ _ _ fits⟩
  exact (read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans
    (read_store _ _ _ _ ptr)

def Back (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc ok : Nat) (a : RAM) :=
  ∃ fuel w, Preserved v w ∧ w 10 = ok ∧ Link.AtPC text domain s fuel pc w a

theorem Args.target (abi : Args v pc sel) (saved : Preserved v w) :
    jalrTarget (w 1) 0 = address pc := by
  rw [saved 1 rfl, abi.link, target_aligned abi.back (by unfold address origin; omega)]

theorem Code.oneByte (code : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (source+28) w m)
    (abi : Args v pc sel) (saved : Preserved v w)
    (out : w 13 = v 12) (ptr : w 11 = p) (one : w 10 = 1) :
    Back text domain s v pc 1 (output v p 1 m) := by
  have := abi.room
  refine ⟨fuel+3, w, saved, one, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.one, abi.target saved, dispatch_zero, out,
    show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store ptr (Link.Reaches.store one (Link.Reaches.tail _ _ _ _))

theorem Code.writeSpan (code : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (source+116) w m)
    (abi : Args v pc sel) (saved : Preserved v w)
    (out : w 13 = v 12) (ptr : w 10 = p) (size : w 11 = len) :
    Back text domain s v pc 1 (output v p len m) := by
  have := abi.room
  refine ⟨fuel+4, put w 10 1, saved.trans (.put_reg _ _ _ rfl), rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.span, abi.target saved, dispatch_zero, out,
    show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store ptr (Link.Reaches.store size (Link.Reaches.tail _ _ _ _))

theorem Code.missing (code : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (source+141) w m)
    (abi : Args v pc sel) (saved : Preserved v w) :
    Back text domain s v pc 0 m := by
  have step := code.reject w
  rw [abi.target saved, dispatch_zero] at step
  exact ⟨_, _, saved.trans (.put_reg _ _ _ rfl), rfl, hit.then_tail image (by decide) step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
