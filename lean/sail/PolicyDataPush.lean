import PolicyDataRegister

/-! Destination 15 bypasses the register writer. The
  rs_write_value tail-calls deque_push for bank zero, retaining the
  original span and return address and disabling overwrite. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w : Registers} {writer cell push fuel pool pc : Nat}

structure Route (code : List Insn) (writer push : Nat) : Prop where
  setup : ∀ op w, runSegment code op 3 (writer+2) w =
    .read 8 (op.plus (w 10) 344) fun d =>
      let t := put (put (put w 10 d) 11 (op.plus 0 0)) 14 (op.plus 0 0)
      .tail (address (writer+5)) t
  target : Link.tailTarget code (writer+5) = some (address push)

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
    (dst : w 11 = 15) (room : w 10+352 ≤ 2^64)
    (field : Mapped domain 8 (w 10+344)) (pointer : readLE m 8 (w 10+344) = pool) :
    ∃ t, Preserved w t ∧ Args t pc pool (w 12) (w 13) 0 false ∧
      Link.AtPC text domain s (fuel+7) push t m := by
  have first := path.push rv w
  dsimp only at first
  rw [if_neg (fun ne => ne (show w 11 = put w 14 (rv.plus 0 15) 14 from dst))] at first
  let a := put w 14 (rv.plus 0 15)
  have next := hit.then_tail image (by decide) first
  have args : Link.AtPC text domain s (fuel+5) (writer+5)
      (put (put (put a 10 pool) 11 0) 14 0) m := by
    apply next.then_segment image (k := 3) (by decide)
    rw [route.setup, show rv.plus (a 10) 344 = w 10+344 from
      Nat.mod_eq_of_lt (by change w 10+344 < 2^64; omega)]
    exact Link.Reaches.load field pointer (.tail _ _ _ _)
  obtain ⟨_, tail⟩ := Link.tailJump route.target
  have out := args.then_tail image (by decide) (tail _)
  refine ⟨_, ?_, ?_, out⟩
  · intro i safe
    have ne : i ≠ 6 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 14 := by simp [volatile] at safe; omega
    simp only [a, put, ne, ↓reduceIte]
  exact ⟨link, rfl, rfl, rfl, rfl, rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
