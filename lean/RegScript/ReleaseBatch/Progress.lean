import RegScript.ReleaseBatch

namespace RegScript.ReleaseBatch

theorem arg_suffix (count : Nat) (bs t : Bytes) (a : Arg) (h : readArg count bs=some (a,t)) :
    t <:+ bs := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    unfold readArg at h
    by_cases src : b.toNat≤count
    · simp only [src,guard,if_true,pure,bind,Option.bind_some] at h
      cases hs : u32 bs with
      | none => simp [hs] at h
      | some pair =>
        obtain ⟨v,r⟩ := pair
        have suff := (u32_suffix hs).trans (List.suffix_cons b bs)
        by_cases z : b=0
        · simp only [hs,Option.bind_some,z,if_true] at h
          change ((if v≤520 then some () else none).bind fun _ =>
            (if v≤r.length then some (r.take v,r.drop v) else none).bind
              fun p => some (Arg.literal p.1,p.2)) = some (a,t) at h
          split at h <;> simp_all only [Option.bind_none,Option.bind_some,reduceCtorEq]
          split at h <;> simp_all only [Option.bind_none,Option.bind_some,reduceCtorEq,Option.some.injEq,Prod.mk.injEq]
          obtain ⟨_,rfl⟩ := h
          exact (List.drop_suffix _ _).trans suff
        · simp [hs,z] at h; obtain ⟨_,rfl⟩ := h; exact suff
    · simp [src,guard,failure] at h

end RegScript.ReleaseBatch
