import ExecShaAdvance

/-! The update loop consumes a positive chunk on every iteration. Compose chunks with exact continuation semantics, including a partial initial block. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}
  {u : Registers} {p pc n k : Nat} {st : Extensions.StreamingSha.State} {xs ys : Bytes}

theorem Code.loop (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+30) w a)
    (live : Live domain v w pc sp ctx a p xs.length st)
    (writes : Writes sp ctx a m) (src : SourceOp.Borrow domain a p xs)
    (safe : Separate sp ctx p xs.length) (bound : st.count+xs.length < 2^64)
    (nonempty : xs ≠ []) :
    Answer text domain s v pc m sp ctx (Extensions.StreamingSha.extend st xs) := by
  suffices ∀ n, xs.length ≤ n →
      Answer text domain s v pc m sp ctx (Extensions.StreamingSha.extend st xs) from
    this _ (Nat.le_refl _)
  intro n limit
  induction n generalizing s w a fuel p st xs with
  | zero =>
    have := List.length_pos_iff.mpr nonempty
    omega
  | succ n ih =>
    let k := chunkSize st xs.length
    let x := xs.take k
    let rest := xs.drop k
    have size : x.length = k := by
      unfold x k chunkSize
      rw [List.length_take]
      omega
    have pos : 0 < k := by
      have := live.state.used
      have := List.length_pos_iff.mpr nonempty
      unfold k chunkSize
      omega
    have len : k ≤ xs.length := Nat.min_le_right _ _
    have safe' : Separate sp ctx p x.length := by
      unfold Separate at *
      omega
    refine code.receive image hit live (src.take k) safe' size src.room bound ?_
    intro back f t b advanced changed next
    change Live _ _ _ _ _ _ _ (p+x.length) (xs.length-x.length)
      (Extensions.StreamingSha.extend st x) at advanced
    have split : x ++ rest = xs := List.take_append_drop _ _
    rw [← split, ← extend_append]
    have remaining : rest.length = xs.length-x.length := by
      rw [size]
      exact List.length_drop
    rw [← remaining] at advanced next
    have total : (Extensions.StreamingSha.extend st x).count+rest.length < 2^64 := by
      change st.count+x.length+rest.length < _
      have lengths := congrArg List.length split
      rw [List.length_append] at lengths
      omega
    by_cases done : rest = []
    · rw [if_pos (by rw [done]; rfl)] at next
      have small := advanced.state.used
      rw [done,short_extend _ _ (by simp only [List.length_nil]; omega), List.append_nil,
        List.length_nil,Nat.add_zero]
      exact code.leave image next advanced.toFrame advanced.state (changed.trans writes)
    have := List.length_pos_iff.mpr done
    rw [if_neg (by omega)] at next
    have apart : Separate sp ctx (p+x.length) rest.length := by
      unfold Separate at *
      omega
    have nextSrc : SourceOp.Borrow domain a (p+x.length) rest := by
      rw [size]
      exact src.drop len
    exact ih next advanced (changed.trans writes)
      (changed.src live.space apart nextSrc) apart total done (by omega)

theorem Code.run (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (args : Args domain v pc m sp ctx p st xs) :
    Answer text domain s v pc m sp ctx (Extensions.StreamingSha.extend st xs) := by
  by_cases empty : xs = []
  · subst xs
    exact code.noop image hit args
  obtain ⟨_, _, _, live, writes, next⟩ := code.enter image hit args empty
  exact code.loop image next live writes (writes.src args.space (args.separate empty) args.source)
    (args.separate empty) args.bound empty

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
