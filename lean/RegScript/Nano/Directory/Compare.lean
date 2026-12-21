import RegScript.Nano.Directory.Code

namespace RegScript.NanoBase.DirectoryCode
open CandidateProbe

/-- Compare a wire word with a constant. Decisions run from most to
least significant bit, and both continuations share the original frame. -/
def greater (source : Fin w → Fin n) (k : Nat) (yes no : Body n) : (bits : Nat) → bits≤w → Body n
  | 0,_ => no
  | i+1,h =>
    let rest := greater source k yes no i (by omega)
    if k.testBit i then .branch (source ⟨i,by omega⟩) rest no else .branch (source ⟨i,by omega⟩) yes rest

private theorem greater_nat (source : Fin w → Fin n) (k : Nat) (yes no : Body n) (f : Frame n) (x : Nat)
    (encoded : ∀ i, f (source i) = x.testBit i.val) (i : Nat) (h : i≤w) :
    run (greater source k yes no i h) f =
      if k%2^i < x%2^i then run yes f else run no f := by
  induction i with
  | zero => simp [greater,Nat.mod_one]
  | succ i ih =>
    have read : f (source ⟨i,by omega⟩) = x.testBit i := encoded _
    have km := Nat.mod_lt k (Nat.two_pow_pos i)
    have xm := Nat.mod_lt x (Nat.two_pow_pos i)
    have kd := Nat.mod_lt (k/2^i) (by decide : 0<2)
    have xd := Nat.mod_lt (x/2^i) (by decide : 0<2)
    change _ = if k%2^(i+1)<x%2^(i+1) then _ else _
    rw [greater,Nat.mod_pow_succ (x:=k),Nat.mod_pow_succ (x:=x)]
    cases kc : k.testBit i <;> cases xc : x.testBit i
    all_goals
      have xc' := xc
      simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not,decide_eq_true_eq] at kc xc
      first | have ka : k/2^i%2 = 0 := by omega | have ka : k/2^i%2 = 1 := by omega
      first | have xa : x/2^i%2 = 0 := by omega | have xa : x/2^i%2 = 1 := by omega
      simp only [xc',ka,xa,if_true,if_false,
        Bool.false_eq_true,run,read,Nat.mul_zero,Nat.mul_one,Nat.add_zero,ih (by omega)]
      repeat' split
      all_goals first | rfl | omega

theorem greater_word (source : Fin w → Fin n) (k : Nat) (bound : k<2^w) (yes no : Body n) (f : Frame n) :
    run (greater source k yes no w (Nat.le_refl _)) f =
      if k < (PinnedWord.value source f).toNat then run yes f else run no f := by
  rw [greater_nat source k yes no f (PinnedWord.value source f).toNat (fun i => (bits_at (fun j => f (source j)) i).symm),
    Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (PinnedWord.value source f).isLt]

def fail (valid : Frame n → Prop) (view : Frame n → σ) : Op valid view where
  body := .reject
  effect := fun _ => none
  correct _ _ := .none

def list (ops : List (Op valid view)) : Op valid view := ops.foldr seq (skip valid view)

theorem list_eq {view : Frame n → σ} (ops : List (Op valid view)) (s : σ) :
    (list ops).effect s = ops.foldlM (fun st p => p.effect st) s := by
  induction ops generalizing s with
  | nil => rfl
  | cons p ps ih =>
    change (p.effect s).bind _ = (p.effect s).bind _
    cases p.effect s with | none => rfl | some t => exact ih t

def whenGreater (source : Fin w → Fin n) (limit : Nat) (fit : limit<2^w) (value : σ → BitVec w)
    (word : ∀ f, PinnedWord.value source f = value (view f)) (yes no : Op valid view) : Op valid view where
  body := greater source limit yes.body no.body w (Nat.le_refl _)
  effect s := if limit < (value s).toNat then yes.effect s else no.effect s
  correct f ok := by
    rw [greater_word _ _ fit,word]
    split
    · exact yes.correct f ok
    · exact no.correct f ok

end RegScript.NanoBase.DirectoryCode
