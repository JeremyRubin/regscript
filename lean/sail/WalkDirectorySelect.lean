import WalkDirectoryRegisters
import WalkDirectoryCopy

/-! Compute each descriptor address from the index. Compare body
  pointers only when there is a preceding descriptor. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}

def ReadRow (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v r : Registers)
    (m : RAM) (site i p : Nat) : Prop :=
  ∃ cost w, Link.AtPC text domain s cost (site-10) w m ∧ Indexed v r w i ∧
    w 10 = p ∧ w 22 = 32 * i

theorem DirectoryLoop.firstRow (code : DirectoryLoop (loadLinked text 0) site)
    (image : Link.Image text) (args : TableArgs domain v r)
    (hit : Link.AtPC text domain s fuel (site-18) w m) (state : Indexed v r w 0)
    (fields : Row domain v m 0 origin body) :
    ReadRow text domain s v r m site 0 (origin+body.1) := by
  have index := code.index rv w
  rw [state.index, if_pos rfl] at index
  have first := hit.then_tail image (by decide) index
  have sp : w 2 = v 2 := (state.saved 2 (by decide) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans args.sp
  have := fields.pointer.fits
  unfold row at this
  have get : Link.AtPC text domain s (fuel+2+1) (site-10)
      (put (put w 22 0) 10 (origin+body.1)) m := by
    apply first.then_segment image (by decide)
    rw [code.first]
    change Link.Reaches _ (.read 8 (rv.plus (w 2) 24) _) _ _
    rw [sp, show rv.plus (v 2) 24 = v 2+24 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load fields.pointer.mapped fields.pointer.read (Link.Reaches.tail _ _ _ _)
  exact ⟨_, _, get, (state.setSlot 0).preserve (Preserved.put_reg _ _ _ rfl), rfl, rfl⟩

def SameRow (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v r : Registers)
    (m : RAM) (site i : Nat) : Prop :=
  ∃ cost w, Link.AtPC text domain s cost (site-12) w m ∧ Indexed v r w i ∧ w 11 = row v i

theorem row_succ (v : Registers) (i : Nat) : row v (i+1) = row v i+32 := by
  simp only [row, Nat.mul_succ, Nat.add_assoc]

theorem DirectoryLoop.laterRow {prior : Nat × List UInt8} (code : DirectoryLoop (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site-18) w m)
    (state : Indexed v r w (i+1)) (old : Row domain v m i origin prior)
    (fields : Row domain v m (i+1) origin body) :
    ReadRow text domain s v r m site (i+1) (origin+body.1) ∨
      (prior.1 = body.1 ∧ SameRow text domain s v r m site (i+1)) := by
  have := fields.pointer.fits
  have fits : row v (i+1) < 2^64 := by omega
  have shift : rv.left (i+1) 5 = 32 * (i+1) := by
    change ((i+1) <<< 5) % 2^64 = _
    unfold row at fits
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have index := code.index rv w
  rw [state.index, if_neg (Nat.succ_ne_zero _), shift] at index
  let u := put w 22 (32 * (i+1))
  have atCompare : Link.AtPC text domain s (fuel+2) (site-16) u m :=
    hit.then_tail image (by decide) index
  let t := put (put (put u 11 (row v (i+1))) 12 (origin+prior.1)) 10 (origin+body.1)
  have now : Indexed v r u (i+1) := state.setSlot _
  have abi : Preserved u t :=
    ((Preserved.put_reg u 11 _ rfl).trans (Preserved.put_reg _ 12 _ rfl)).trans
      (Preserved.put_reg _ 10 _ rfl)
  have add : rv.plus (u 9) (u 22) = row v (i+1) := by
    rw [now.table]; exact Nat.mod_eq_of_lt fits
  have prev : rv.plus (row v (i+1)) (2^64-32) = row v i := by
    change (row v (i+1)+(2^64-32)) % 2^64 = _
    rw [row_succ] at fits ⊢
    omega
  have back : Link.AtPC text domain s (fuel+2+4)
      (if origin+body.1 ≠ origin+prior.1 then site-10 else site-12) t m := by
    apply atCompare.then_segment image (by decide)
    rw [code.compare, add]
    dsimp only
    rw [prev,
      show rv.plus (row v (i+1)) 0 = row v (i+1) from Nat.mod_eq_of_lt fits]
    refine Link.Reaches.load old.pointer.mapped old.pointer.read ?_
    refine Link.Reaches.load fields.pointer.mapped fields.pointer.read ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  split at back
  · exact .inl ⟨_, _, back, now.preserve abi, rfl, rfl⟩
  exact .inr ⟨by omega, _, _, back, now.preserve abi, rfl⟩

theorem DirectoryLoop.loadLength (code : DirectoryLoop (loadLinked text 0) site)
    (image : Link.Image text) (get : ReadRow text domain s v r m site i (origin+body.1))
    (fields : Row domain v m i origin body) :
    ∃ cost w, Link.AtPC text domain s cost (site-8) w m ∧ Indexed v r w i ∧
      w 22 = row v i ∧ w 10 = origin+body.1 ∧ w 11 = body.2.length := by
  obtain ⟨f, t, hit, state, pointer, scaled⟩ := get
  have := fields.length.fits
  have add : rv.plus (t 9) (t 22) = row v i := by
    rw [state.table, scaled]
    exact Nat.mod_eq_of_lt (show row v i < 2^64 by omega)
  let u := put (put t 22 (row v i)) 11 body.2.length
  have entry : Link.AtPC text domain s (f+2) (site-8) u m := by
    apply hit.then_segment image (by decide)
    rw [code.length, add]
    dsimp only
    rw [show rv.plus (row v i) 8 = row v i+8 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load fields.length.mapped fields.length.read (Link.Reaches.tail _ _ _ _)
  exact ⟨_, _, entry, (state.setSlot _).preserve (Preserved.put_reg _ 11 _ rfl), rfl, pointer, rfl⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
