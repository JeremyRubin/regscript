import RegScript.Nano.Batch.Frame

namespace RegScript.NanoBase.BatchContext
open ReleaseBatch ReleaseControl UlebSelect PolicyShape

/-- Both call opcodes and each record in a batch consult the same
directory. Markers take effect only after reading the entire record. -/
structure Ports (m : Nat) where
  lookup : BatchFrame.Lookup m
  arity : UInt8 → (Nat → Body m) → Body m
  marker : UInt8 → Body m → Body m → Body m
  definition : Fin m

structure Ready (p : Ports m) (f : Frame m) (d : Directory) (mode : Option Nat) : Prop where
  lookup : BatchFrame.Bound p.lookup d.cursorBanks f
  small : d.cursorBanks.length ≤ 255
  arity : ∀ id next, run (p.arity id next) f =
    (arities d)[id.toNat]?.bind (fun n => run (next n.toNat) f)
  marker : ∀ id yes no, run (p.marker id yes no) f =
    if callMarker d mode id.toNat then run yes f else run no f
  definition : f p.definition = mode.isSome
  routines : d.arities.length = d.routines.length
  returns : d.arities.length = d.returns.length

def entry (p : Ports m) (id : UInt8) (xs : BytePins m) (len : Nat)
    (stop : Body m) (next : Nat → Body m) : Body m :=
  p.arity id (fun count => BatchFrame.arguments p.lookup
    (fun used => p.marker id stop (next used)) count xs len 1)

theorem entry_eq (p : Ports m) (id : UInt8) (xs : BytePins m) (bs : Bytes)
    (stop : Body m) (next : Nat → Body m) (f : Frame m) (d : Directory) (mode : Option Nat)
    (enc : Encoded xs f bs) (ready : Ready p f d mode) :
    run (entry p id xs bs.length stop next) f =
      (record (arities d) d.cursorBanks.length (id::bs)).bind fun (c,t) =>
        if callMarker d mode c.id then run stop f else run (next ((id::bs).length-t.length)) f := by
  rw [entry,ready.arity,record]
  cases (arities d)[id.toNat]? with
  | none => rfl
  | some a =>
    simp only [bind,Option.bind_some,BatchFrame.arguments_eq _ _ _ _ _ _ _ _ enc ready.lookup ready.small]
    cases h : readArgs d.cursorBanks.length a.toNat bs with
    | none => rfl
    | some pair =>
      obtain ⟨args,t⟩ := pair
      have := (args_suffix _ _ _ _ _ h).length_le
      simp only [Option.bind_some,pure,ready.marker,List.length_cons,
        show 1+(bs.length-t.length)=bs.length+1-t.length by omega]

theorem record_bound {d : Directory} {bs tail : Bytes} {c : Call}
    (parsed : record (arities d) d.cursorBanks.length bs = some (c,tail)) :
    c.id < d.arities.length := by
  cases bs with
  | nil => contradiction
  | cons id bs =>
    simp only [record,bind,Option.bind_eq_some_iff,Prod.exists] at parsed
    obtain ⟨a,found,_,_,_,_,rfl⟩ := parsed
    simpa [arities] using List.getElem?_eq_some_iff.mp found |>.choose

end RegScript.NanoBase.BatchContext
