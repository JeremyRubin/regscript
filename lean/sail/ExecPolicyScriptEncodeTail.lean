import ExecPolicyScriptEncodeBits
import ExecPolicyScriptEncodeOutput

/-! The last byte either has room for the sign or the helper
  appends a dedicated sign byte. Only negative values need a
  second write in the former case. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptEncode

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM.CPolicyEncode

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m a : RAM}
  {text : List Nat} {site pc fuel dst n d : Nat} {x : UInt64}

private theorem Code.extendSign (code : Code (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+18) w m)
    (link : w 1 = address pc) (fits : address pc < 2^64)
    (room : dst+9 < 2^64) (mapped : Mapped domain 9 dst)
    (small : n < 8) (count : w 10 = n+1) (arg : w 11 = x.toNat)
    (ptr : w 12 = dst+(n+1)) :
    Output text domain s w pc m dst (n+1) [signByte (VM.CPolicyEncode.negative x)] := by
  let bit := rv.right x.toNat 63
  let u := put (put (put w 11 bit) 11 (rv.left bit 7)) 10 (n+1+1)
  let z := storeLE m 1 (dst+(n+1)) (signByte (VM.CPolicyEncode.negative x)).toNat
  have kept : Preserved w u := by
    unfold u
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨fuel+5, u, z, kept, fun i outside => store_outside _ _ _ _ _ (by omega), ?_, rfl,
    SourceOp.Borrow.one (by omega) (fun i lo hi => mapped i (by omega) (by omega))
      (read_store m 1 _ _ (signByte (VM.CPolicyEncode.negative x)).toNat_lt)⟩
  apply hit.then_segment image (by decide)
  rw [code.extend, ptr, arg, count, show rv.plus (dst+(n+1)) 0 = dst+(n+1) from
    Nat.mod_eq_of_lt (by omega), show rv.plus (n+1) 1 = n+1+1 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (signValue x) ?_
  rw [finish.jump (w := u) ((kept _ rfl).trans link) fits]
  exact .tail _ _ _ _

private theorem Code.finalSign (code : Code (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+14) w
      (storeLE m 1 (dst+n) d.toUInt8.toNat))
    (link : w 1 = address pc) (fits : address pc < 2^64)
    (room : dst+9 < 2^64) (mapped : Mapped domain 9 dst)
    (small : n < 8) (count : w 10 = n+1) (arg : w 11 = x.toNat)
    (ptr : w 12 = dst+(n+1)) :
    Output text domain s w pc m dst n [d.toUInt8 ||| signByte (VM.CPolicyEncode.negative x)] := by
  let b := d.toUInt8
  let z := storeLE m 1 (dst+n) b.toNat
  have slot : Mapped domain 1 (dst+n) := fun i lo hi => mapped i (by omega) (by omega)
  have stored : readLE z 1 (dst+n) = b.toNat := read_store m 1 _ _ b.toNat_lt
  have step := code.negative rv w
  simp only [arg, ScriptEncode.sign] at step
  cases neg : VM.CPolicyEncode.negative x <;> rw [neg] at step
  · rw [if_neg (by decide)] at step
    have ret := (code.done rv w).trans (finish.jump link fits)
    have noSign : d.toUInt8 ||| signByte false = b := by simp [signByte, b]
    rw [noSign]
    exact ⟨_, w, z, .refl _, fun i area => store_outside _ _ _ _ _ (by omega),
      (hit.then_tail image (by decide) step).then_tail image (by decide) ret,
      count, SourceOp.Borrow.one (by omega) slot stored⟩
  rw [if_pos rfl] at step
  let last := b ||| (128 : UInt8)
  let u := put (put w 11 b.toNat) 11 (rv.join b.toNat 128)
  let r := storeLE z 1 (dst+n) last.toNat
  have kept : Preserved w u := Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
  refine ⟨fuel+1+4, u, r, kept, fun i area => (store_outside z 1 _ last.toNat i
    (by omega)).trans (store_outside m 1 _ b.toNat i (by omega)), ?_, count,
    SourceOp.Borrow.one (by omega) slot (read_store z 1 _ _ last.toNat_lt)⟩
  apply (hit.then_tail image (by decide) step).then_segment image (by decide)
  rw [code.patch, ptr, signAddress room small]
  refine Link.Reaches.load slot stored ?_
  have write : rv.byte (rv.join b.toNat 128) = last.toNat := by
    have eq : rv.join b.toNat 128 = last.toNat := (UInt8.toNat_or b 128).symm
    rw [eq]
    exact Nat.mod_eq_of_lt last.toNat_lt
  refine Link.Reaches.store write ?_
  rw [finish.jump (w := u) ((kept _ rfl).trans link) fits]
  exact .tail _ _ _ _

theorem Code.lastDigit (code : Code (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+11) w
      (storeLE m 1 (dst+n) d.toUInt8.toNat))
    (link : w 1 = address pc) (fits : address pc < 2^64)
    (room : dst+9 < 2^64) (mapped : Mapped domain 9 dst)
    (small : n < 8) (count : w 10 = n+1) (arg : w 11 = x.toNat)
    (ptr : w 12 = dst) (final : d < 256) :
    Output text domain s w pc m dst n (PolicyNumber.encodeMagnitude d (VM.CPolicyEncode.negative x)) := by
  let z := storeLE m 1 (dst+n) d.toUInt8.toNat
  have eq : d.toUInt8.toNat = d := Nat.mod_eq_of_lt final
  have stored : readLE z 1 (dst+n) = d := (read_store m 1 _ _ d.toUInt8.toNat_lt).trans eq
  let u := put (put w 12 (dst+(n+1))) 13 (rv.signed 8 d)
  have kept : Preserved w u := Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
  have step : Link.AtPC text domain s (fuel+3)
      (if d < 128 then site+14 else site+18) u z := by
    apply hit.then_segment image (by decide)
    rw [code.sign, ptr, count,
      show rv.plus dst (n+1) = dst+(n+1) from Nat.mod_eq_of_lt (by omega)]
    dsimp only
    rw [signAddress room small]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) stored ?_
    change Link.Reaches _ (if rv.signedKey (rv.signed 8 d) < rv.signedKey 0 then _ else _) _ _
    simp only [signedByte d final, ite_not]
    split <;> exact .tail _ _ _ _
  rw [PolicyNumber.encodeMagnitude.eq_def]
  dsimp only
  split
  · rw [if_pos (by assumption)] at step
    exact (code.finalSign image step ((kept _ rfl).trans link) fits room mapped small
      count arg rfl).before kept
  rw [if_neg (by assumption)] at step
  exact (code.extendSign image step ((kept _ rfl).trans link) fits room mapped small
    count arg rfl).prepend kept mapped (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptEncode
