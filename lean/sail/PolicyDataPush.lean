import PolicyDataRegister

/-! Destination 15 bypasses the register writer. With deques active,
  rs_write_value tail-calls deque_push for bank zero, retaining the
  original span and return address and disabling overwrite. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w : Registers} {writer cell push fuel pool pc : Nat}

structure Route (code : List Insn) (writer push : Nat) : Prop where
  load : ∀ op w, runSegment code op 2 (writer+2) w =
    .read 8 (op.plus (w 10) 352) fun d =>
      if d = 0 then .tail (address (writer+15)) (put w 11 d)
      else .tail (address (writer+4)) (put w 11 d)
  setup : ∀ op w, runSegment code op 3 (writer+4) w =
    let t := put (put (put w 10 (op.plus (w 11) 0)) 11 (op.plus 0 0)) 14 (op.plus 0 0)
    .tail (address (writer+7)) t
  target : Link.tailTarget code (writer+7) = some (address push)

structure Args (v : Registers) (pc pool ptr len bank : Nat) (replace : Bool) : Prop where
  link : v 1 = address pc
  pointer : v 10 = pool
  id : v 11 = bank
  data : v 12 = ptr
  size : v 13 = len
  overwrite : v 14 = replace.toNat

theorem Route.run (route : Route (loadLinked text 0) writer push)
    (path : Batch.RegisterPath (loadLinked text 0) writer cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel writer w m) (link : w 1 = address pc)
    (dst : w 11 = 15) (room : w 10+360 ≤ 2^64)
    (field : Mapped domain 8 (w 10+352)) (pointer : readLE m 8 (w 10+352) = pool)
    (packed : pool ≠ 0) :
    ∃ t, Preserved w t ∧ Args t pc pool (w 12) (w 13) 0 false ∧
      Link.AtPC text domain s (fuel+9) push t m := by
  have first := path.push rv w
  dsimp only at first
  rw [if_neg (fun ne => ne (show w 11 = put w 14 (rv.plus 0 15) 14 from dst))] at first
  let a := put w 14 (rv.plus 0 15)
  have next := hit.then_tail image (by decide) first
  have loaded : Link.AtPC text domain s (fuel+4) (writer+4) (put a 11 pool) m := by
    apply next.then_segment image (k := 2) (by decide)
    rw [route.load, show rv.plus (a 10) 352 = w 10+352 from
      Nat.mod_eq_of_lt (by change w 10+352 < 2^64; omega)]
    refine Link.Reaches.load field pointer ?_
    rw [if_neg packed]
    exact Link.Reaches.tail _ _ _ _
  have args := loaded.then_tail image (by decide) (route.setup rv _)
  obtain ⟨_, tail⟩ := Link.tailJump route.target
  have out := args.then_tail image (by decide) (tail _)
  refine ⟨_, ?_, ?_, out⟩
  · intro i safe
    have ne : i ≠ 6 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 14 := by simp [volatile] at safe; omega
    simp only [a, put, ne, ↓reduceIte]
  have low : pool < 2^64 := pointer ▸ read_fits m 8 (w 10+352)
  exact ⟨link, show rv.plus pool 0 = pool from Nat.mod_eq_of_lt low, rfl, rfl, rfl, rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
