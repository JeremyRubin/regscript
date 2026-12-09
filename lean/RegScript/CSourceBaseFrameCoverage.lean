import RegScript.CSourceMixedWalk

namespace RegScript.CSource.MixedExec
open Wire

private theorem fixed_shape {n : Nat} {wire args rest : Bytes}
    (found : fixed n wire = some (.op args rest)) :
    args.length = n ∧ args ++ rest = wire := by
  by_cases len : (wire.take n).length = n
  · simp only [fixed, span, if_pos len, bind, Option.bind_some, pure, Option.some.injEq,
      Frame.op.injEq] at found
    obtain ⟨rfl,rfl⟩ := found
    exact ⟨len,List.take_append_drop ..⟩
  · simp only [fixed, span, if_neg len, bind, Option.bind_none, reduceCtorEq] at found

private theorem vector_shape {i : Nat} {wire args rest : Bytes}
    (found : vector i wire = some (.op args rest)) :
    ∃ n, args[i]? = some n ∧ args.length = i+1+n.toNat := by
  unfold vector at found
  cases read : wire[i]? with
  | none => simp [read] at found
  | some n =>
    simp only [read] at found
    obtain ⟨len, all⟩ := fixed_shape found
    have inRange : i < args.length := by omega
    rw [← all, List.getElem?_append_left inRange] at read
    exact ⟨n,read,len⟩

private theorem one {h : UInt8} {args rest wire : Bytes}
    (accept : ∀ a, Supported h [a]) (found : fixed 1 wire = some (.op args rest)) : Supported h args := by
  have len := (fixed_shape found).1
  obtain a | ⟨a,as⟩ := args <;> simp at len
  cases as <;> simp_all

private theorem three {h : UInt8} {args rest wire : Bytes}
    (accept : ∀ a b c, Supported h [a,b,c]) (found : fixed 3 wire = some (.op args rest)) : Supported h args := by
  have len := (fixed_shape found).1
  obtain _ | ⟨a,args⟩ := args <;> simp at len
  obtain _ | ⟨b,args⟩ := args <;> simp at len
  obtain _ | ⟨c,args⟩ := args <;> simp at len
  subst args; exact accept a b c

private theorem four {h : UInt8} {args rest wire : Bytes}
    (accept : ∀ a b c d, Supported h [a,b,c,d]) (found : fixed 4 wire = some (.op args rest)) : Supported h args := by
  have len := (fixed_shape found).1
  obtain _ | ⟨a,args⟩ := args <;> simp at len
  obtain _ | ⟨b,args⟩ := args <;> simp at len
  obtain _ | ⟨c,args⟩ := args <;> simp at len
  obtain _ | ⟨d,args⟩ := args <;> simp at len
  subst args; exact accept a b c d

private theorem five {h : UInt8} {args rest wire : Bytes}
    (accept : ∀ a b c d f, Supported h [a,b,c,d,f]) (found : fixed 5 wire = some (.op args rest)) :
    Supported h args := by
  have len := (fixed_shape found).1
  obtain _ | ⟨a,args⟩ := args <;> simp at len
  obtain _ | ⟨b,args⟩ := args <;> simp at len
  obtain _ | ⟨c,args⟩ := args <;> simp at len
  obtain _ | ⟨d,args⟩ := args <;> simp at len
  obtain _ | ⟨f,args⟩ := args <;> simp at len
  subst args; exact accept a b c d f

private theorem equal {h : UInt8} {args rest wire : Bytes} (family : h.toNat/16 = 12)
    (found : frame h wire = some (.op args rest)) : Supported h args := by
  by_cases upgrade : h = 0xcf
  · simp [frame, upgrade] at found
  cases wire with
  | nil => simp [frame, family, upgrade] at found
  | cons rhs tail =>
    by_cases lit : rhs = 0xff
    · subst rhs
      cases tail with
      | nil => simp [frame, family, upgrade] at found
      | cons n payload =>
        simp only [frame, family, upgrade, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true] at found
        obtain ⟨len,all⟩ := fixed_shape found
        obtain ⟨a,b,body,rfl⟩ : ∃ a b body, args = a :: b :: body := by
          cases args with
          | nil => simp at len; omega
          | cons a xs =>
            cases xs with
            | nil => simp at len; omega
            | cons b body => exact ⟨_,_,_,rfl⟩
        simp only [List.length_cons] at len
        simp only [List.cons_append, List.cons.injEq] at all
        obtain ⟨rfl,rfl,_⟩ := all
        exact .equal (.literal b body (by omega)) family upgrade
    · have f : fixed 1 (rhs :: tail) = some (.op args rest) := by
        simpa [frame, family, upgrade, lit] using found
      obtain ⟨len,all⟩ := fixed_shape f
      obtain _ | ⟨a,args⟩ := args <;> simp at len
      subst args
      simp at all
      exact .equal (.selected a (by rwa [all.1])) family upgrade

private theorem repeat_ne_op {h : UInt8} {args rest wire : Bytes} (fam : h.toNat/16 = 5)
    (found : frame h wire = some (.op args rest)) : False := by
  by_cases loop : h = 0x50
  · subst h
    cases wire with
    | nil => contradiction
    | cons c xs =>
      cases xs with
      | nil => contradiction
      | cons len tail =>
        simp only [frame, fam, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind,
          Option.bind_eq_some_iff, Prod.exists] at found
        obtain ⟨_, _, _, eq⟩ := found
        cases eq
  · simp [frame, fam, loop] at found

/-- Reverse the byte scanner for all ordinary base frames. The PATH case
is supplied by its five-operand execution refinement. -/
theorem supported_of_base_frame_of_path (h : UInt8) (wire args rest : Bytes) (ordinary : h.toNat/16 ≠ 11)
    (path : ∀ a b c d f, h.toNat/16 = 7 → Supported h [a,b,c,d,f])
    (found : frame h wire = some (.op args rest)) : Supported h args := by
  let k := h.toNat/16
  have max := h.toNat_lt
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by dsimp [k]; omega
  rcases cases with f|f|f|f|f|f|f|f|f|f|f|f|f|f|f
  all_goals change h.toNat/16 = _ at f
  · exact one (fun a => .byte a (.inl f)) (by simpa [frame, f] using found)
  · obtain ⟨n, selector, len⟩ := vector_shape (i := 1) (by simpa [frame,f] using found)
    obtain _ | ⟨w,args⟩ := args <;> simp at selector
    obtain _ | ⟨count,sels⟩ := args <;> simp at selector
    subst n
    exact .hash w count sels (by simp at len; omega) f
  · simp [frame,f] at found
  · exact four (fun a b c d => .slice a b c d f) (by simpa [frame,f] using found)
  · exact four (fun a b c d => .joinBits a b c d f) (by simpa [frame,f] using found)
  · exact (repeat_ne_op f found).elim
  · obtain ⟨n, selector, len⟩ := vector_shape (i := 0) (by simpa [frame,f] using found)
    obtain _ | ⟨count,sels⟩ := args <;> simp at selector
    subst n
    exact .join count sels (by simp at len; omega) f
  · exact five (fun a b c d tag => path a b c d tag f) (by simpa [frame,f] using found)
  · simp [frame,f] at found
  · exact four (fun a b c d => .digits a b c d f) (by simpa [frame,f] using found)
  · exact three (fun a b c => .sumAbs a b c f) (by simpa [frame,f] using found)
  · exact equal f found
  · exact one (fun a => .byte a (.inr f)) (by simpa [frame, f] using found)
  · obtain ⟨n, selector, len⟩ := vector_shape (i := 4) (by simpa [frame,f] using found)
    obtain _ | ⟨a,args⟩ := args <;> simp at selector
    obtain _ | ⟨b,args⟩ := args <;> simp at selector
    obtain _ | ⟨c,args⟩ := args <;> simp at selector
    obtain _ | ⟨d,args⟩ := args <;> simp at selector
    obtain _ | ⟨count,sels⟩ := args <;> simp at selector
    subst n
    exact .chain a b c d count sels (by simp at len; omega) f
  · simp [frame,f] at found

end RegScript.CSource.MixedExec
