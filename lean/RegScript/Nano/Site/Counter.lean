import RegScript.Nano.Control.TapeWalk

namespace RegScript.NanoBase.WalkSite
open ControlBranch CandidateProbe TapeWalk

/-- The site register is a checked unsigned 32-bit accumulator. -/
def siteBits (v : Nat) : Frame 32 := fun i => v.testBit i.val

private def ripple : Nat → Nat → Body 32
  | 0,_ => .reject
  | n+1,k => if hk : k<32 then
      let i := ⟨k,hk⟩
      .branch i ((.literal i false : Body 32).seq (ripple n (k+1))) (.literal i true)
    else .reject

private def digits : Nat → Nat → Nat → Body 32
  | 0,_,_ => .skip
  | n+1,k,v =>
    if v=0 then .skip else
      let next := digits n (k+1) (v/2)
      if v%2=1 then (ripple (n+1) k).seq next else next

/-- The scalar program emits carries only where the static increment
has a set bit. The caller provides the live accumulated offset. -/
def add (out : Layout 32 m) (amount : Nat) : Plan m :=
  if amount≥2^32 then reject else .action (out.link (digits 32 0 amount))

private theorem setBit (x k : Nat) (zero : x.testBit k=false) (i : Nat) :
    (x+2^k).testBit i=if i=k then true else x.testBit i := by
  by_cases same : i=k
  · subst i;simp only [if_true,Nat.add_comm x,Nat.testBit_two_pow_add_eq,zero,Bool.not_false]
  rw [if_neg same]
  let p := 2^k
  let q := 2^(k+1)
  have block : q=p*2 := Nat.pow_succ _ _
  have bit : x/p%2=0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at zero
    exact (Nat.mod_two_eq_zero_or_one (x/p)).resolve_right (of_decide_eq_false zero)
  have low : x%q<p := by
    change x%2^(k+1)<2^k
    rw [Nat.mod_pow_succ,show x/2^k%2=0 from bit,Nat.mul_zero,Nat.add_zero]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have small : x%q+p<q := by omega
  have orig : q*(x/q)+x%q=x := Nat.div_add_mod x q
  have fresh : x+p=q*(x/q)+(x%q+p) := by omega
  rw [fresh,Nat.testBit_two_pow_mul_add _ small _]
  have base := congrArg (fun z : Nat => z.testBit i) orig
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos (k+1))) _] at base
  rw [←base]
  split
  · rw [Nat.add_comm,Nat.testBit_two_pow_add_gt (by omega)]
  · rfl

private theorem noCarry (x k : Nat) (small : x<2^32) (index : k<32) (zero : x.testBit k=false) :
    x+2^k<2^32 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [setBit x k zero,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) hi))

private theorem flip (x k : Nat) (on_ : x.testBit k=true) :
    2^k≤x ∧ (x-2^k).testBit k=false := by
  have at_ := Nat.ge_two_pow_of_testBit on_
  have inv := Nat.testBit_two_pow_add_eq (x-2^k) k
  rw [Nat.add_sub_of_le at_,on_] at inv
  refine ⟨at_,?_⟩
  cases h : (x-2^k).testBit k with
  | false => rfl
  | true => rw [h] at inv;contradiction

private theorem ripple_eq (n k x : Nat) (extent : k+n=32) (small : x<2^32) :
    run (ripple n k) (siteBits x)=if x+2^k<2^32 then some (siteBits (x+2^k)) else none := by
  induction n generalizing k x with
  | zero =>
    have eq : k=32 := by omega
    subst k;simp [ripple,run]
  | succ n ih =>
    have hk : k<32 := by omega
    let i : Fin 32 := ⟨k,hk⟩
    rw [ripple,dif_pos hk,run]
    change (if x.testBit k then _ else _)=_
    cases mark : x.testBit k with
    | false =>
      have write : (fun j : Fin 32 => if j=i then true else siteBits x j)=siteBits (x+2^k) := by
        funext j;simp only [siteBits];rw [setBit x k mark]
        by_cases equal : j=i
        · subst j;simp [i]
        · rw [if_neg equal,if_neg (fun h => equal (Fin.ext h))]
      rw [if_pos (noCarry x k small hk mark)];exact congrArg some write
    | true =>
      let y := x-2^k
      obtain ⟨lower,zero⟩ := flip x k mark
      have back : y+2^k=x := Nat.sub_add_cancel lower
      have result : y+2^(k+1)=x+2^k := by rw [Nat.pow_succ];omega
      have write : (fun j : Fin 32 => if j=i then false else siteBits x j)=siteBits y := by
        funext j
        by_cases equal : j=i
        · subst j;change (if i=i then false else _) = y.testBit k;rw [if_pos rfl];exact zero.symm
        · rw [if_neg equal]
          change x.testBit j.val=y.testBit j.val
          rw [←back,setBit y k zero,if_neg (fun h => equal (Fin.ext h))]
      change run (ripple n (k+1)) (fun j => if j=i then false else siteBits x j)=_
      rw [write,ih (k+1) y (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le ..) small),result]

private theorem digits_eq (n k v x : Nat) (len : k+n=32) (small : x<2^32) (fits : v<2^n) :
    run (digits n k v) (siteBits x)=if x+2^k*v<2^32 then some (siteBits (x+2^k*v)) else none := by
  induction n generalizing k v x with
  | zero =>
    have z : v=0 := by simpa [Nat.lt_one_iff] using fits
    subst v;simp [digits,run,small]
  | succ n ih =>
    by_cases z : v=0
    · subst v;simp [digits,run,small]
    rw [digits,if_neg z]
    have half : v/2<2^n := by rw [Nat.pow_succ] at fits;omega
    have left := Nat.mod_add_div v 2
    by_cases odd : v%2=1
    · rw [if_pos odd,run,ripple_eq (n+1) k x len small]
      have sum : x+2^k+2^(k+1)*(v/2)=x+2^k*v := by
        rw [Nat.pow_succ,Nat.mul_assoc,Nat.add_assoc]
        have prod := Nat.mul_add (2^k) 1 (2*(v/2))
        rw [Nat.mul_one] at prod
        rw [←prod,show 1+2*(v/2)=v by omega]
      by_cases enough : x+2^k<2^32
      · rw [if_pos enough,Option.bind_some,ih (k+1) (v/2) (x+2^k) (by omega) enough half,sum]
      · rw [if_neg enough,if_neg (by omega : ¬x+2^k*v<2^32)];rfl
    · rw [if_neg odd,ih (k+1) (v/2) x (by omega) small half]
      have sum : 2^(k+1)*(v/2)=2^k*v := by rw [Nat.pow_succ,Nat.mul_assoc,show 2*(v/2)=v by omega]
      rw [sum]

theorem add_eq (out : Layout 32 m) (f : Frame m) (amount x : Nat) (small : x<2^32) (initial : out.get f=siteBits x) :
    eval (add out amount) f=if x+amount<2^32 then some (out.put f (siteBits (x+amount))) else none := by
  rw [add]
  by_cases big : amount≥2^32
  · rw [if_pos big,if_neg (by omega)];rfl
  · rw [if_neg big,eval,Layout.link_eq,initial,digits_eq 32 0 amount x rfl small (by omega)]
    simp only [Nat.pow_zero,Nat.one_mul]
    split <;> rfl

end RegScript.NanoBase.WalkSite
