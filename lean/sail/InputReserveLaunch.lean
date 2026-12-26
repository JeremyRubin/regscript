import InputReserveCode
import InputAuthMemory

/-! When no balance was supplied, the single-program reservation uses the
  measured physical size and a fresh block budget. Its output is the
  remaining field of the initialized machine. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {base pc fuel start reserve total wire bytes : Nat}

def reserveRAM (m : RAM) (base total : Nat) :=
  storeLE (storeLE (storeLE m 8 (base+56) total) 8 (base+64) (base+432)) 4 (base+76) 4000000

theorem reserveRAM.keep {k : Nat} (away : k < base+56 ∨ base+80 ≤ k) :
    reserveRAM m base total k = m k := by
  unfold reserveRAM
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]

structure ReserveCall (w : Registers) (m : RAM) (base start total wire bytes : Nat) : Prop where
  sp : w 2 = base
  link : w 1 = address (start+180)
  budget : w 10 = base+76
  input : w 11 = base+56
  count : w 12 = 1
  output : w 13 = base+100
  remaining : readLE m 4 (base+76) = 4000000
  physical : readLE m 8 (base+56) = total
  program : readLE m 8 (base+64) = base+432
  data : readLE m 8 (base+432) = wire
  length : readLE m 8 (base+440) = bytes

theorem reserveRAM.fields (stack : Stack domain base caller pc m)
    (fixed : Fixed base caller w) (size : readLE m 8 base = total)
    (data : readLE m 8 (base+432) = wire) (length : readLE m 8 (base+440) = bytes) :
    ReserveCall (put (reserveArgs rv w total) 1 (address (start+180)))
      (reserveRAM m base total) base start total wire bytes := by
  have := stack.top
  have := stack.room
  have addr (n : Nat) (small : n ≤ 432) : rv.plus (w 2) n = base+n := by
    rw [fixed.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have count : total < 256^8 := size ▸ read_fits m 8 _
  refine ⟨fixed.sp, rfl, addr 76 (by decide), addr 56 (by decide), rfl,
    addr 100 (by decide), read_store _ _ _ _ (by decide), ?_, ?_, ?_, ?_⟩
  · unfold reserveRAM
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ count
  · unfold reserveRAM
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · exact (read_same _ _ fun k lo hi => reserveRAM.keep (by omega)).trans data
  exact (read_same _ _ fun k lo hi => reserveRAM.keep (by omega)).trans length

theorem ReserveCode.launch (code : ReserveCode (loadLinked text 0) start reserve)
    (setup : SetupCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+162) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (pool : readLE m 8 (base+40) = 0) (size : readLE m 8 base = total)
    (data : readLE m 8 (base+432) = wire) (length : readLE m 8 (base+440) = bytes) :
    ∃ t, Link.AtPC text domain s (fuel+15) reserve t (reserveRAM m base total) ∧
      Fixed base caller t ∧ ReserveCall t (reserveRAM m base total) base start total wire bytes := by
  have := stack.top
  have := stack.room
  have addr (n : Nat) (small : n ≤ 432) : rv.plus base n = base+n :=
    Nat.mod_eq_of_lt (by omega)
  let v := put w 10 0
  have next : Link.AtPC text domain s (fuel+2) (start+167) v m := by
    apply hit.then_segment image (k := 2) (by decide)
    rw [setup.pooled, fixed.sp, addr 40 (by decide)]
    exact Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) pool
      (Link.Reaches.tail _ _ _ _)
  have held : Fixed base caller v := fixed.write 10 0 rfl
  have args : Link.AtPC text domain s (fuel+13) (start+178) (reserveArgs rv v total)
      (reserveRAM m base total) := by
    apply next.then_segment image (k := 11) (by decide)
    rw [code.args, held.sp, addr 0 (by decide), addr 56 (by decide), addr 64 (by decide),
      addr 432 (by decide), addr 76 (by decide)]
    refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) size ?_
    refine Link.Reaches.store rfl (Link.Reaches.store rfl ?_)
    have cap : rv.low (rv.plus 0x3d1000 (2^64-1792)) = 4000000 := by decide +kernel
    exact Link.Reaches.store cap (Link.Reaches.tail _ _ _ _)
  refine ⟨_, args.then_tail image (by decide) (Replay.direct_call code.call _), ?_,
    reserveRAM.fields stack held size data length⟩
  apply Fixed.link
  unfold reserveArgs
  iterate 8 refine Fixed.write ?_ _ _ (by decide)
  exact held

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
