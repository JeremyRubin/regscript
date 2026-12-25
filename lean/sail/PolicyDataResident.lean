import PolicyDataWrite

/-! Establish all write_cell inputs from the incoming policy memory.
  The mask is in the deque, before the reader. The workspace and
  source span must survive the extra 64-byte write_cell frame. -/
namespace RegScript.RV64.SailProof.PolicyOp.Move

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand writer cell p len : Nat}
  {sel : UInt8} {bs : List UInt8} {work : Work}

variable {workspace width d mask : Nat}

structure Workspace (domain : Nat → Prop) (v : Registers) (m : RAM)
    (d mask workspace width : Nat) : Prop where
  room : 64 ≤ base v
  stack : Mapped domain 64 (base v-64)
  pool : readLE m 8 (v 10+352) = d
  location : v 2 ≤ d+1872 ∧ d+1874 ≤ v 11
  mapped : Mapped domain 2 (d+1872)
  preserve : readLE m 2 (d+1872) = mask
  pointer : readLE m 8 (v 10) = workspace
  limit : workspace+(4080+15*width) ≤ 2^64
  storage : Mapped domain (4080+15*width) workspace
  gap : workspace+(4080+15*width) ≤ base v-64 ∨
    v 11+24 ≤ workspace ∧ (workspace+(4080+15*width) ≤ v 10 ∨ v 10+360 ≤ workspace)
  size : readLE m 4 (workspace+4056) = width
  positive : 0 < width
  bound : width ≤ 520

def charged (v : Registers) (m : RAM) (len : Nat) (input : List UInt8)
    (work : Work) (p n : Nat) :=
  receipt v (spanRAM v (verifyRAM v len input m) p n) (bodyCost work (VM.units n))

theorem charged.keep {i n : Nat}
    (stack : Stack domain v pc) (away : i < base v ∨ v 2 ≤ i)
    (cursor : i < v 11+16 ∨ v 11+24 ≤ i) (meter : i < v 10+16 ∨ v 10+24 ≤ i) :
    charged v m len bs work p n i = m i := by
  have := stack.top
  unfold charged
  rw [receipt_outside _ _ _ _ meter, spanRAM, store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]
  exact verifyRAM.keep stack away cursor

theorem Workspace.request {input : List UInt8}
    (ws : Workspace domain v m d mask workspace width)
    (data : VerifyMachine domain v m work) (below : v 11+24 ≤ v 10)
    (arg : Write domain v w pc policy (charged v m len input work p bs.length) p bs)
    (hit : Link.AtPC text domain s fuel cell w (charged v m len input work p bs.length))
    (small : v 13 < 15) (fits : bs.length ≤ width) :
    let z := charged v m len input work p bs.length
    CellWrite.Request domain w (policy+843) z (v 10) d (v 13) p bs.length mask ∧
      CellWrite.Resident domain w z (v 10) workspace width := by
  have := arg.stack.top
  have := ws.location
  have := ws.gap
  have := data.room
  have := arg.sp
  have := data.above
  have := ws.bound
  have pool : d ≠ 0 := ws.pool ▸ data.packed
  have high : ∀ i, v 10 ≤ i → i < v 10+360 → i < v 10+16 ∨ v 10+24 ≤ i →
      charged v m len input work p bs.length i = m i :=
    fun _ _ _ safe => charged.keep arg.stack (by omega) (by omega) safe
  refine ⟨⟨arg.cellStack hit ws.room ws.stack, arg.machine, arg.dest, arg.ptr, arg.len, small,
    by omega, ⟨by omega, fun k lo hi => data.mapped k (by omega) (by omega), by omega, ?_⟩,
    pool, ⟨by omega, ws.mapped, by omega, ?_⟩⟩,
    ⟨⟨by omega, fun k lo hi => data.mapped k lo (by omega), by omega, ?_⟩,
      ⟨ws.limit, ws.storage, ?_⟩, ?_, ws.positive, ws.bound⟩⟩
  · exact (read_same _ _ (fun i lo hi => high _ (by omega) (by omega) (by omega))).trans ws.pool
  · exact (read_same _ _ (fun i lo hi => charged.keep arg.stack
      (by omega) (by omega) (by omega))).trans ws.preserve
  · exact (read_same _ _ (fun i lo hi => high _ lo (by omega) (by omega))).trans ws.pointer
  · unfold CellWrite.base; omega
  exact (read_same _ _ (fun i lo hi => charged.keep arg.stack
    (by omega) (by omega) (by omega))).trans ws.size

/-- Empty bank entries require no readable source in the writer's frame. -/
theorem AtSpan.residentCopy {input : List UInt8}
    (span : AtSpan text domain s v pc policy writer (verifyRAM v len input m) work p bs)
    (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy)
    (store : Writer (loadLinked text 0) writer cell) (image : Link.Image text)
    (ws : Workspace domain v m d mask workspace width)
    (data : VerifyMachine domain v m work) (below : v 11+24 ≤ v 10)
    (small : v 13 < 15) (fits : bs.length ≤ width)
    (ordinary : 2 ^ v 13 &&& mask = 0)
    (away : bs.length ≠ 0 → p+bs.length ≤ base v-64 ∨ base v ≤ p)
    (enough : VM.units bs.length ≤ work.remaining.toNat) :
    ∃ w, w 2 = base v ∧
      let z := charged v m len input work p bs.length
      let final := CellWrite.residentRAM (CellWrite.saved w z) workspace width (v 13) p bs.length
      Link.ThroughMoves text domain (Copied text domain v pc final (workspace+2016+2*v 13)
        (CellWrite.residentPtr workspace width (v 13)) bs) s := by
  unfold AtSpan at span
  dsimp only at span
  rw [if_neg (Nat.not_lt.mpr enough)] at span
  obtain ⟨_, _, arg, hit⟩ := span
  obtain ⟨w, active, next⟩ := arg.toCell store.route image hit small (Nat.le_trans fits ws.bound)
  obtain ⟨args, target⟩ := ws.request data below active next small fits
  have := active.sp
  have := active.value.room
  have := active.stack.top
  have := ws.gap
  have := ws.location
  exact ⟨w, active.sp, active.resident code layout store image next args target
    (fun live => ⟨by omega, active.value.mapped, by unfold CellWrite.base; have := away live; omega⟩) ordinary fits
    (by omega)⟩

theorem AtSpan.resident {input : List UInt8}
    (span : AtSpan text domain s v pc policy writer (verifyRAM v len input m) work p bs)
    (code : Code (loadLinked text 0) policy operand writer)
    (layout : Layout (loadLinked text 0) policy)
    (store : Writer (loadLinked text 0) writer cell) (image : Link.Image text)
    (ws : Workspace domain v m d mask workspace width)
    (data : VerifyMachine domain v m work) (below : v 11+24 ≤ v 10)
    (small : v 13 < 15) (fits : bs.length ≤ width)
    (ordinary : 2 ^ v 13 &&& mask = 0)
    (away : p+bs.length ≤ base v-64 ∨ base v ≤ p)
    (enough : VM.units bs.length ≤ work.remaining.toNat) :
    ∃ w, w 2 = base v ∧
      let z := charged v m len input work p bs.length
      let final := CellWrite.residentRAM (CellWrite.saved w z) workspace width (v 13) p bs.length
      Link.ThroughMoves text domain (Copied text domain v pc final (workspace+2016+2*v 13)
        (CellWrite.residentPtr workspace width (v 13)) bs) s :=
  span.residentCopy code layout store image ws data below small fits ordinary (fun _ => away) enough

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Move
