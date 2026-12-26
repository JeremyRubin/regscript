import ZstdFseLoop
import ZstdFseLoopRead

/-! A trace records each low field, its optional extra bit, the signed
    store and every following zero skip. Each completed step extends
    the initialized prefix of the same frequency array. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev Fields := List (Nat × Bool)

structure Iteration (domain : Nat → Prop) (w : Registers) (m : RAM)
    (t : Registers) (a : RAM) (r u v : Registers) : Prop where
  live : 0 < t 19
  read : Frequency t a r u
  before : LoopState domain w m u a (u 13)
  bounds : StoreBounds u
  store : StoredStep u a v
  after : LoopState domain w m v (storedFrequency u a) (v 13)
  progress : t 13 < v 13
  next : u 23 ≠ 1 → v 13 = t 13+1
  mass : v 19 + (u 23 - 1 + ZstdFse.tailSlot (u 23)) = t 19
  nonzero : v 14 = if u 23 = 1 then t 14 else t 14+1

inductive Parsed (domain : Nat → Prop) (w : Registers) (m : RAM) (z : Registers) (b : RAM) :
    Registers → RAM → Fields → Prop where
  | done (empty : z 19 = 0) : Parsed domain w m z b z b []
  | step {t a r u v fields} (head : Iteration domain w m t a r u v)
      (tail : Parsed domain w m z b v (storedFrequency u a) fields) :
      Parsed domain w m z b t a ((valueLow r,valueExtra r a) :: fields)

variable {domain : Nat → Prop} {w t r u v z : Registers} {m a b : RAM} {fields : Fields}

theorem Iteration.index (h : Iteration domain w m t a r u v) : u 13 = t 13 := by
  apply h.read.kept <;> decide

theorem Iteration.symbol (h : Iteration domain w m t a r u v) (i : Nat) (lt : i < v 13) :
    readLE (storedFrequency u a) 2 (sp w+14+2 * i) =
      if i < t 13 then readLE a 2 (sp w+14+2 * i)
      else if i = t 13 then frequencyBits (u 23) else 0 := by
  have eq := h.before.storedSymbol h.bounds (Nat.le_trans h.after.count h.after.limit) i lt
  rwa [h.index] at eq

theorem Parsed.prefix (run : Parsed domain w m z b t a fields) (i : Nat) (lt : i < t 13) :
    readLE b 2 (sp w+14+2 * i) = readLE a 2 (sp w+14+2 * i) := by
  induction run with
  | done => rfl
  | step head _ ih =>
    have bound := Nat.lt_trans lt head.progress
    rw [ih bound,head.symbol i bound,if_pos lt]

theorem Parsed.totals (run : Parsed domain w m z b t a fields) :
    ∃ positive rare, ZstdFse.totals (t 19) fields = some (positive,rare) := by
  induction run with
  | done empty => exact ⟨0,0,by rw [empty,ZstdFse.totals,if_pos rfl]⟩
  | @step t a r u v fields head _ ih =>
    obtain ⟨positive,rare,rest⟩ := ih
    have mass := head.mass
    have rem : t 19 - (u 23-1 + ZstdFse.tailSlot (u 23)) = v 19 := by omega
    rw [ZstdFse.totals,if_pos ⟨head.live,head.read.low⟩]
    dsimp only
    rw [← head.read.value,rem,rest]
    exact ⟨_,_,rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
