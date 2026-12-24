import RegScript.Nano.Encoding.UlebWidth
import RegScript.Nano.Program.PolicyShape
import RegScript.ReleaseBatch.Progress

namespace RegScript.NanoBase.BatchFrame
open ReleaseBatch UlebSelect PolicyShape

/-- The selector is either zero for a literal or one of two operations
on a declared cursor. A cursor argument can occupy all five ULEB bytes. -/
abbrev Lookup (m : Nat) := Nat → (Nat → Body m) → Body m

def Bound (lookup : Lookup m) (banks : Bytes) (f : Frame m) :=
  ∀ sel next, run (lookup sel next) f =
    banks[(sel-1)/2]?.bind (fun id => run (next id.toNat) f)

def argument (p : BytePins m) (n : Nat) (lookup : Lookup m) (k : Nat → Body m) : Body m :=
  UlebSelect.compile p n (min 510 (2^32-1)) true (fun sel w =>
    if sel = 0 then
      UlebSelect.compile (offset p w) (n-w) (min 520 (2^32-1)) true (fun size count =>
        if size≤n-w-count then k (w+count+size) else .reject) 5
    else lookup sel (fun _ =>
      UlebWidth.compile (offset p w) (n-w) 32 true (fun count => k (w+count)) 5)) 5

theorem advance {bs rest : Bytes} (h : rest <:+ bs) :
    bs.drop (bs.length-rest.length) = rest := by
  obtain ⟨pre,rfl⟩ := h
  simp

theorem dropped (p : BytePins m) (f : Frame m) (bs rest : Bytes) (enc : Encoded p f bs)
    (h : rest <:+ bs) : Encoded (offset p (bs.length-rest.length)) f rest := by
  simpa only [advance h] using offset_eq p f bs enc (bs.length-rest.length)

private theorem literal_eq (p : BytePins m) (xs : Bytes) (k : Nat → Body m) (f : Frame m)
    (enc : Encoded p f xs) (prefixLen : Nat) :
    run (UlebSelect.compile p xs.length (min 520 (2^32-1)) true (fun size count =>
        if size≤xs.length-count then k (prefixLen+count+size) else .reject) 5) f =
      (u32 xs).bind (fun (size, tail) =>
        if size≤520 ∧ size≤tail.length then run (k (prefixLen+xs.length-(tail.drop size).length)) f
        else none) := by
  rw [bounded_eq p xs 520 _ f enc]
  unfold bounded
  cases val : u32 xs with
  | none => rfl
  | some pair =>
    obtain ⟨size,tail⟩ := pair
    have bound := (u32_suffix val).length_le
    by_cases ok : size≤520 <;> by_cases fits : size≤tail.length <;>
      simp [ok,fits,guard,show xs.length-(xs.length-tail.length)=tail.length by omega,
        failure,run,show prefixLen+(xs.length-tail.length)+size=prefixLen+xs.length-tail.length+size by omega]
    congr 2; omega

theorem argument_eq (p : BytePins m) (bs banks : Bytes) (lookup : Lookup m) (k : Nat → Body m)
    (f : Frame m) (enc : Encoded p f bs) (bound : Bound lookup banks f) (small : banks.length≤255) :
    run (argument p bs.length lookup k) f =
      (readArg banks.length bs).bind (fun a => run (k (bs.length-a.2.length)) f) := by
  rw [argument,bounded_eq p bs 510 _ f enc]
  unfold bounded readArg
  cases sel : u32 bs with
  | none => rfl
  | some pair =>
    obtain ⟨selector,xs⟩ := pair
    have suff := u32_suffix sel
    have le := suff.length_le
    have tail := dropped p f bs xs enc suff
    have len : bs.length-(bs.length-xs.length)=xs.length := by omega
    by_cases literal : selector=0
    · subst selector
      simp only [guard, show (0:Nat)≤510 by decide, if_true, bind, Option.bind_some, pure, len,
        literal_eq _ _ _ _ tail, Nat.sub_add_cancel le]
      cases val : u32 xs with
      | none => rfl
      | some pair =>
        obtain ⟨size,t⟩ := pair
        change (if size≤520 ∧ size≤t.length then _ else none) =
          ((if size≤520 then some () else none).bind (fun _ =>
            (if size≤t.length then some (t.take size,t.drop size) else none).bind
              (fun q => some (Arg.literal q.1,q.2)))).bind _
        by_cases ok : size≤520 <;> by_cases fits : size≤t.length <;> simp [ok,fits]
    · by_cases valid : selector≤2*banks.length
      · have fits : selector≤510 := by omega
        have live : (selector-1)/2<banks.length := by omega
        simp only [guard,fits,valid,if_true,literal,if_false,bind,Option.bind_some,pure,len,bound _ _,
          List.getElem?_eq_getElem live,UlebWidth.eq_source _ _ _ _ tail]
        cases val : u32 xs with
        | none => rfl
        | some pair =>
          obtain ⟨v,t⟩ := pair
          have := (u32_suffix val).length_le
          simp only [Option.bind_some]
          congr 2; omega
      · have dead : banks.length≤(selector-1)/2 := by omega
        by_cases fits : selector≤510 <;> cases u32 xs <;>
          simp [guard,fits,valid,literal,bound _ _,List.getElem?_eq_none dead,failure]

def arguments (lookup : Lookup m) (k : Nat → Body m) :
    Nat → BytePins m → Nat → Nat → Body m
  | 0, _, _, used => k used
  | n+1, p, len, used => argument p len lookup (fun w =>
      arguments lookup k n (offset p w) (len-w) (used+w))

theorem arguments_eq (p : BytePins m) (bs banks : Bytes) (lookup : Lookup m) (k : Nat → Body m)
    (n used : Nat) (f : Frame m) (enc : Encoded p f bs) (bound : Bound lookup banks f)
    (small : banks.length≤255) :
    run (arguments lookup k n p bs.length used) f =
      (readArgs banks.length n bs).bind (fun a => run (k (used+(bs.length-a.2.length))) f) := by
  induction n generalizing p bs used with
  | zero => simp [arguments, readArgs]
  | succ n ih =>
    rw [arguments,argument_eq _ _ _ _ _ _ enc bound small, readArgs]
    cases parsed : readArg banks.length bs with
    | none => rfl
    | some pair =>
      obtain ⟨a,t⟩ := pair
      have suff := arg_suffix _ _ _ _ parsed
      have len := suff.length_le
      simp only [bind, Option.bind_some, show bs.length-(bs.length-t.length)=t.length by omega,
        ih _ _ _ (dropped p f bs t enc suff)]
      cases more : readArgs banks.length n t with
      | none => rfl
      | some pair =>
        obtain ⟨as,r⟩ := pair
        have := (args_suffix _ _ _ _ _ more).length_le
        simp only [pure, Option.bind_some]
        congr 2; omega

end RegScript.NanoBase.BatchFrame
