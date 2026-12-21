import RegScript.Nano.Walk.BatchFrame

namespace RegScript.NanoBase.WalkBatch
open ControlBranch ReleaseBatch

/-- The decoded BATCH dimensions are the exact widths used for both
fixed debits, the bank cursor reset and the eight-bit visit loop. -/
theorem dimensions (routines banks free : Nat) (wire : Bytes) (v : BatchFrame.Fields) (b : Batch)
    (chosen : BatchFrame.plan routines wire=some v)
    (decoded : (BatchFrame.unpack routines wire v).1.decode banks free=some b) :
    b.arities.length=routines ∧ b.banks.length=v.count ∧ b.visits=(wire.headD 0).toNat+1 := by
  obtain ⟨sz,sw,c,cw⟩ := v
  simp [Raw.decode,guard,Option.bind_eq_some_iff] at decoded
  obtain ⟨_,_,_,_,_,rfl⟩ := decoded
  simp only [BatchFrame.unpack,List.length_take,List.length_drop]
  simp [BatchFrame.plan,guard,Option.bind_eq_some_iff] at chosen
  obtain ⟨_,_,_,_,_,_,_,_,_,room,rfl,rfl,rfl,rfl⟩ := chosen
  exact ⟨Nat.min_eq_left (by omega),Nat.min_eq_left (by omega),trivial⟩

private def visitSpec (e : Effects σ) (b : Batch) (i : Nat) (t : σ) := do
  let u ← e.debit ((4*b.banks.length+7)/8) t
  visit e b.banks i b.records (List.replicate b.banks.length 0) u

private theorem forget {r : α → β → Prop} {q : α → Prop} {x : Option α} {y : Option β}
    (h : Option.Rel (fun a b => r a b ∧ q a) x y) : Option.Rel r x y := by
  cases h with | none => exact .none | some good => exact .some good.1

/-- The physical setup debits once, clears the visit slot and executes
every release ordinal in order. Rejection in any visit propagates. -/
theorem visits (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (first routines : Nat) (v : BatchFrame.Fields) (e : Effects σ) (b : Batch) (rel : Frame m → σ → Prop)
    (f : Frame m) (t : σ) (held : rel f t) (arities : b.arities.length=routines) (cursors : b.banks.length=v.count)
    (count : ∀ g t,rel g t → b.visits=(CandidateProbe.octet g (getByte p first)).toNat+1)
    (charge : ∀ g t, rel g t → Option.Rel rel (run (fee ((routines+v.count+7)/8) 0) g) (e.debit ((routines+v.count+7)/8) t))
    (stable : ∀ g t ord,rel g t → rel ((visitOrdinal p.scratch).put g (LoopOrdinal.encode ord)) t)
    (body : ∀ i,i<b.visits → ∀ g t, rel g t → (visitOrdinal p.scratch).get g=LoopOrdinal.encode i →
      Option.Rel (fun out state => rel out state ∧ (visitOrdinal p.scratch).get out=LoopOrdinal.encode i)
        (eval (visitBody p fee call first routines v) g) (do
          let paid ← e.debit ((4*b.banks.length+7)/8) t
          visit e b.banks i b.records (List.replicate b.banks.length 0) paid)) :
    Option.Rel rel (eval (replay p fee call first routines v) f) (execute e b t) := by
  let slot := visitOrdinal p.scratch
  let one := visitBody p fee call first routines v
  let loop := Plan.counted (getByte p first) (one.seq (.action (LoopOrdinal.bump slot)))
  change Option.Rel rel ((run (fee ((routines+v.count+7)/8) 0) f).bind (fun g =>
    (run (slot.link (Product.constant (LoopOrdinal.encode 0))) g).bind (fun z => (eval loop z).bind some)))
    ((e.debit ((b.arities.length+b.banks.length+7)/8) t).bind (fun u => (List.range b.visits).foldlM (fun t i => visitSpec e b i t) u))
  rw [arities,cursors]
  apply LoopOrdinal.bind (charge _ _ held)
  intro g u start
  rw [Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some]
  let cleared := slot.put g (LoopOrdinal.encode 0)
  have active : rel cleared u := stable g u 0 start
  have eq := LoopOrdinal.counted_eq (getByte p first) slot one (visitSpec e b) rel cleared u b.visits
    (count _ _ active) active (Layout.get_put ..) stable body
  rw [correct] at eq
  change Option.Rel rel ((eval loop cleared).bind some) _
  rw [show (eval loop cleared).bind some=eval loop cleared by cases eval loop cleared <;> rfl]
  exact forget eq

end RegScript.NanoBase.WalkBatch
