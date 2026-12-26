import ExecPolicyPackCompactWord
import ExecPolicyPackCompactLoop

/-! The high prefixes choose the width. Subtracting 65536 before
  comparing against 0xffff0000 distinguishes tags 254 and 255. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy fuel p n k : Nat} {work : Work} {xs : Bytes}

private theorem temp (h : Active domain v w pc m) (i x : Nat) (reg : volatile i = true) :
    Active domain v (put w i x) pc m :=
  h.keep (.put_reg _ _ _ reg) fun _ _ _ => rfl

private theorem Code.single (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+273) w m) (active : Active domain v w pc m)
    {b : UInt8} (value : w 13 = b.toNat) :
    Encoded text domain s v pc policy m [b] := by
  have := active.stack.top
  have := active.stack.fits 2
  let z := storeLE m 1 (base v+560) b.toNat
  refine ⟨fuel+3, put w 13 1, z,
    active.keep (.put_reg _ _ _ rfl) (fun i lo hi => store_outside _ _ _ _ _ (by omega)),
    rfl, fun i gap => store_outside _ _ _ _ _ (by omega), ⟨by simp; omega,
      fun i lo hi => active.stack.mapped i (by omega) (by simp at hi; omega), ?_⟩, ?_⟩
  · rintro (_|i) x found
    · cases found
      exact read_store _ _ _ _ b.toNat_lt
    simp at found
  apply hit.then_segment image (by decide)
  rw [code.tiny, active.sp, value, show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store (Nat.mod_eq_of_lt b.toNat_lt) (.tail _ _ _ _)

private theorem marker.limit {a : Nat} (amount : a+65536 = n-n%256) :
    rv.ltU a 4294901760 = if n ≤ 4294967295 then 1 else 0 := by
  simp only [rv,sltu]
  split <;> split <;> omega

private theorem marker.field (op : Alu) (w : Registers) : marker op w 11 =
    op.xor (op.ltU (op.plus (w 11) (2^64-65536)) (op.left 0xffff000 4)) (2^64-1) := by
  simp [marker, put]

private theorem marker.sub (lo : 65536 ≤ n) (hi : n < 2^64) :
    rv.plus (n-n%256) (2^64-65536) + 65536 = n-n%256 := by
  simp only [rv, add]
  omega

private theorem marker.low (a : Nat) : rv.byte (rv.xor a (2^64-1)) = a%256 ^^^ 255 := by
  change (a ^^^ (2^64-1)) % 2^8 = a%2^8 ^^^ 255
  rw [Nat.xor_mod_two_pow, show (2^64-1)%2^8 = 255 by omega]

private theorem marker.edge : rv.left 0xffff000 4 = 4294901760 :=
  octets.shift (x := 0xffff000) (k := 4) (by omega)

private theorem marker.value (high : w 11 = n-n%256)
    (lo : 65536 ≤ n) (hi : n < 2^64) :
    rv.byte (marker rv w 11) = if n ≤ 4294967295 then 254 else 255 := by
  rw [marker.field, high, marker.edge, marker.limit (marker.sub lo hi), marker.low]
  split <;> decide

private theorem Code.mark (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+749) w m) (active : Active domain v w pc m)
    (word : Word w n) :
    let k := if n < 4294967296 then 5 else 9
    ∃ f, Active domain v (put w 13 k) pc m ∧ Link.AtPC text domain s f (policy+832) (put w 13 k) m := by
  have size := code.high w
  simp only [word.2.2.2.2] at size
  dsimp only
  split
  · rename_i small
    rw [if_pos small] at size
    exact ⟨_, temp active 13 5 rfl, (hit.then_tail image (by decide) size).then_tail image
      (by decide) (code.five w)⟩
  rename_i big
  rw [if_neg big] at size
  exact ⟨_, temp active 13 9 rfl, (hit.then_tail image (by decide) size).then_tail image
    (by decide) (code.nine w)⟩

private theorem Code.multi (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+749) w m) (active : Active domain v w pc m)
    (word : Word w n) (valid : n < 2^64) :
    Encoded text domain s v pc policy m
      (if n ≤ 65535 then 253 :: (VM.bigEndian n 2).reverse
       else if n ≤ 4294967295 then 254 :: (VM.bigEndian n 4).reverse
       else 255 :: (VM.bigEndian n 8).reverse) := by
  let k := if n < 4294967296 then 5 else 9
  let u := put w 13 k
  obtain ⟨_, live, next⟩ := code.mark image hit active word
  have test := code.low u
  have zero : u 12 = 0 ↔ n < 65536 := word.2.2.1
  simp only [ne_eq,zero] at test
  split
  · rename_i small
    rw [if_neg (by omega)] at test
    have three := (next.then_tail image (by decide) test).then_tail image (by decide) (code.three rv u)
    have tag : rv.byte (rv.plus 0 (2^64-3)) = (253 : UInt8).toNat := by
      change ((0+(2^64-3))%2^64)%256 = 253
      omega
    exact code.write image three (temp (temp live _ _ rfl) _ _ rfl) rfl tag word.1
      (by decide) (by decide)
  rename_i big
  rw [if_pos (by omega)] at test
  have more := (next.then_tail image (by decide) test).then_tail image (by decide) (code.large rv u)
  have held : Active domain v (marker rv u) pc m := by
    apply live.keep _ fun _ _ _ => rfl
    unfold marker
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have field (op : Alu) : marker op u 13 = k ∧ marker op u 10 = n := ⟨rfl,word.1⟩
  have tag := marker.value (w := u) word.2.1 (by omega) valid
  split
  · rename_i mid
    rw [if_pos mid] at tag
    exact code.write image more held ((field rv).1.trans (by unfold k; rw [if_pos (by omega)])) tag
      (field rv).2 (by decide) (by decide)
  rename_i high
  rw [if_neg high] at tag
  exact code.write image more held ((field rv).1.trans (by unfold k; rw [if_neg (by omega)])) tag
    (field rv).2 (by decide) (by decide)

theorem Code.encode (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+271) w m) (active : Active domain v w pc m)
    (word : Word w n) (valid : n < 2^64) :
    Encoded text domain s v pc policy m (ReleaseWords.compact n.toUInt64) := by
  have branch := code.threshold w
  rw [word.1] at branch
  have live := temp active 15 252 rfl
  have num : n.toUInt64.toNat = n := Nat.mod_eq_of_lt valid
  simp only [ReleaseWords.compact, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, num]
  split
  · rename_i small
    change n < 253 at small
    rw [if_neg (by omega)] at branch
    apply code.single image (hit.then_tail image (by decide) branch) live
    rw [UInt64.toNat_toUInt8, num]
    exact word.2.2.2.1
  rename_i large
  change ¬ n < 253 at large
  rw [if_pos (by omega)] at branch
  exact code.multi image (hit.then_tail image (by decide) branch) live
    ⟨word.1,word.2.1,word.2.2.1,word.2.2.2.1,word.2.2.2.2⟩ valid

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
