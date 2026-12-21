import RegScript.RVPrefixTape
import RegScript.RVZstd

/-! Match every observable effect of read_prefix, including the
partially consumed Input and output pointer on rejection. The caller
provides separate, aligned Input and tape records and a readable body. -/
namespace RegScript.RVPrefix
open RV64 Zstd RestrictedC WordEncoding

def checkedEvents (ptr tape base size minimum : Nat) (tail : List Byte) : List Event :=
  if size < minimum ∨ 4000000 < size then [] else
    .write 8 tape 0 ::
      if size < 131073 then [] else scheduleEvents ptr tape base size tail

private def result (decoded : Option (Nat × List Byte)) :=
  value (decoded.bind fun (size, tail) => Native.finishPrefix size tail)

private theorem checked_eq {ptr tape base size minimum : Nat} (tail : List Byte)
    (record : ptr+16 ≤ 2^64) (out : tape+8 ≤ 2^64)
    (pos : base ≠ 0) (room : base+tail.length < 2^64)
    (bound : size < 2^32) (lo : 0 < minimum) (hi : minimum ≤ 65536) :
    (checked rv ptr tape tail.length (sx 32 size) minimum).matches
      (checkedEvents ptr tape base size minimum tail)
      (if size < minimum then 0 else value (Native.finishPrefix size tail)) := by
  have narrow : sx 32 size < minimum ↔ size < minimum := by unfold sx; split <;> omega
  have huge : 4000000 < sx 32 size ↔ 4000000 < size := by unfold sx; split <;> omega
  have zero : rv.plus tape 0 = tape := add_fit (by omega : tape+0 < 2^64)
  simp only [checked, checkedEvents, zero, narrow, huge,
    show rv.plus 0x3d1000 (2^64-0x700) = 4000000 by decide,
    show rv.plus 0x20000 1 = 131073 by decide, show rv.plus 0 1 = 1 by rfl]
  by_cases low : size < minimum
  · simp only [low, true_or, if_true]
    rfl
  simp only [low, if_false, false_or]
  by_cases high : 4000000 < size
  · rw [if_pos high, if_pos high]
    unfold Native.finishPrefix
    rw [guard, if_neg (fun h => Nat.not_le.mpr high h.2)]
    rfl
  rw [if_neg high, if_neg high, sx, if_pos (by omega : size < 2^(32-1))]
  apply write
  by_cases small : size < 131073
  · rw [if_pos small, if_pos small, plain tail (by omega) (by omega)]
    rfl
  rw [if_neg small, if_neg small]
  exact scheduled_eq tail record out pos room (by omega) (by omega)

def lengthEvents (ptr tape base tag : Nat) (rest : List Byte) : List Event :=
  match tag, rest with
  | 253, a::b::tail =>
    .write 8 ptr (base+3) :: .write 8 (ptr+8) tail.length ::
    .read 1 base 253 :: .read 1 (base+2) b.toNat :: .read 1 (base+1) a.toNat ::
      checkedEvents ptr tape (base+3) (Native.le16 a.toNat b.toNat) 253 tail
  | 254, a::b::c::d::tail =>
    .write 8 ptr (base+5) :: .write 8 (ptr+8) tail.length ::
    .read 1 base 254 :: .read 1 (base+2) b.toNat :: .read 1 (base+1) a.toNat ::
    .read 1 (base+4) d.toNat :: .read 1 (base+3) c.toNat ::
      checkedEvents ptr tape (base+5) (Native.le32 a.toNat b.toNat c.toNat d.toNat) 65536 tail
  | _, _ => []

private theorem load16 (a b : Byte) :
    slli b.toNat 8 ||| a.toNat = sx 32 (Native.le16 a.toNat b.toNat) := by
  have bound := Native.le16_lt a.isLt b.isLt
  have fits : b.toNat <<< 8 < 2^64 := by
    have := b.isLt
    rw [Nat.shiftLeft_eq]
    omega
  rw [slli, Nat.mod_eq_of_lt fits, sx, if_pos (by omega)]
  exact Nat.or_comm ..

private theorem load32 (a b c d : Byte) :
    (slli c.toNat 16 ||| sllw d.toNat 24) ||| (a.toNat ||| slli b.toNat 8) =
      sx 32 (Native.le32 a.toNat b.toNat c.toNat d.toNat) := by
  have top : sllw d.toNat 24 = sx 32 ((d.toNat <<< 24) % 2^32) := by
    unfold sllw slli
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
  rw [Nat.or_comm, Nat.or_comm a.toNat, top]
  exact RVZstd.pack32 a.isLt b.isLt c.isLt d.isLt

private theorem extension (size minimum : Nat) (tail : List Byte) :
    result (do guard (minimum ≤ size); return (size, tail)) =
      if size < minimum then 0 else value (Native.finishPrefix size tail) := by
  rw [guard]
  split
  · rw [if_neg (by omega)]; rfl
  · rw [if_pos (by omega)]; rfl

private theorem short_eq {ptr tape base : Nat} (rest : List Byte)
    (record : ptr+16 ≤ 2^64) (out : tape+8 ≤ 2^64) (room : base+1+rest.length < 2^64) :
    (extended rv (base+1) ptr tape base rest.length 2).matches (lengthEvents ptr tape base 253 rest)
      (result (Native.extendedSize prefixProgram.short rest)) := by
  match rest with
  | [] | [_] => rfl
  | a::b::tail =>
    simp only [List.length_cons] at room
    have packed : result (Native.extendedSize prefixProgram.short (a::b::tail)) =
        if Native.le16 a.toNat b.toNat < 253 then 0
        else value (Native.finishPrefix (Native.le16 a.toNat b.toNat) tail) := by
      exact extension (Native.le16 a.toNat b.toNat) 253 tail
    have p : add ptr 0 = ptr := add_fit (by omega : ptr+0 < 2^64)
    have b0 : add base 0 = base := add_fit (by omega : base+0 < 2^64)
    rw [packed, lengthEvents]
    simp only [extended, List.length_cons, if_neg (show ¬tail.length+1+1 < 2 by omega),
      show rv.plus = add by rfl, show rv.minus = sub by rfl, p, b0,
      show sub (tail.length+1+1) 2 = tail.length by unfold sub; omega,
      add_fit (by omega : base+1+2 < 2^64), add_fit (by omega : ptr+8 < 2^64),
      add_fit (by omega : base+2 < 2^64), add_fit (by omega : base+1 < 2^64)]
    apply write
    apply write
    apply read (by decide)
    apply read b.isLt
    apply read a.isLt
    rw [if_neg (by decide : ¬(253 : Nat) ≠ add 0 253)]
    change (checked rv ptr tape tail.length (slli b.toNat 8 ||| a.toNat) 253).matches _ _
    rw [load16]
    exact checked_eq tail record out (by omega) (by omega)
      (Nat.lt_trans (Native.le16_lt a.isLt b.isLt) (by decide)) (by decide) (by decide)

set_option maxHeartbeats 650000 in
private theorem long_eq {ptr tape base : Nat} (rest : List Byte)
    (record : ptr+16 ≤ 2^64) (out : tape+8 ≤ 2^64) (room : base+1+rest.length < 2^64) :
    (extended rv (base+1) ptr tape base rest.length 4).matches (lengthEvents ptr tape base 254 rest)
      (result (Native.extendedSize prefixProgram.long rest)) := by
  match rest with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | a::b::c::d::tail =>
    simp only [List.length_cons] at room
    have packed : result (Native.extendedSize prefixProgram.long (a::b::c::d::tail)) =
        if Native.le32 a.toNat b.toNat c.toNat d.toNat < 65536 then 0
        else value (Native.finishPrefix (Native.le32 a.toNat b.toNat c.toNat d.toNat) tail) := by
      exact extension (Native.le32 a.toNat b.toNat c.toNat d.toNat) 65536 tail
    have p : add ptr 0 = ptr := add_fit (by omega : ptr+0 < 2^64)
    have b0 : add base 0 = base := add_fit (by omega : base+0 < 2^64)
    rw [packed, lengthEvents]
    simp only [extended, List.length_cons, if_neg (show ¬tail.length+1+1+1+1 < 4 by omega),
      show rv.plus = add by rfl, show rv.minus = sub by rfl, p, b0,
      show sub (tail.length+1+1+1+1) 4 = tail.length by unfold sub; omega,
      add_fit (by omega : base+1+4 < 2^64), add_fit (by omega : ptr+8 < 2^64),
      add_fit (by omega : base+4 < 2^64), add_fit (by omega : base+3 < 2^64),
      add_fit (by omega : base+2 < 2^64), add_fit (by omega : base+1 < 2^64)]
    apply write
    apply write
    apply read (by decide)
    apply read b.isLt
    apply read a.isLt
    rw [if_pos (by decide : (254 : Nat) ≠ add 0 253)]
    apply read d.isLt
    apply read c.isLt
    simp only [show rv.join = (· ||| ·) by rfl, show rv.left = slli by rfl,
      show rv.leftWord = sllw by rfl, load32]
    exact checked_eq tail record out (by omega) (by omega)
      (Native.le32_lt a.isLt b.isLt c.isLt d.isLt) (by decide) (by decide)

def tagEvents (ptr tape base tag : Nat) (rest : List Byte) : List Event :=
  if tag = 0 ∨ tag = 255 then [] else
  if tag < 253 then [.write 8 tape 0] else lengthEvents ptr tape base tag rest

private theorem decoded (tag : Byte) (rest : List Byte) :
    result (Native.prefixLength (tag::rest)) =
      if tag.toNat = 255 then 0 else
      if tag.toNat < 253 then value (Native.finishPrefix tag.toNat rest) else
      if tag.toNat = 253 then result (Native.extendedSize prefixProgram.short rest)
      else result (Native.extendedSize prefixProgram.long rest) := by
  change result (do
    guard (tag.toNat ≠ 255)
    if tag.toNat < 253 then return (tag.toNat, rest)
    Native.extendedSize (if tag.toNat = 253 then prefixProgram.short else prefixProgram.long) rest) = _
  rw [guard]
  by_cases bad : tag.toNat = 255
  · rw [if_neg (fun h => h bad), if_pos bad]; rfl
  rw [if_pos bad, if_neg bad]
  by_cases small : tag.toNat < 253
  · simp only [small, if_true]; rfl
  by_cases mark : tag.toNat = 253 <;> simp only [if_neg small, mark, if_true, if_false] <;> rfl

set_option maxRecDepth 8192 in
private theorem tag_eq {ptr tape base : Nat} (tag : Byte) (rest : List Byte)
    (record : ptr+16 ≤ 2^64) (out : tape+8 ≤ 2^64) (room : base+1+rest.length < 2^64) :
    (tagged rv (base+1) ptr tape base rest.length tag.toNat).matches
      (tagEvents ptr tape base tag.toNat rest) (result (Native.prefixLength (tag::rest))) := by
  have limit := tag.isLt
  have zero : rv.plus tape 0 = tape := add_fit (by omega : tape+0 < 2^64)
  rw [decoded]
  simp only [tagged, tagEvents, zero, show rv.plus 0 255 = 255 by rfl,
    show rv.plus 0 252 = 252 by rfl, show rv.plus 0 253 = 253 by rfl,
    show rv.plus 0 1 = 1 by rfl, show rv.plus 0 2 = 2 by rfl, show rv.plus 0 4 = 4 by rfl]
  by_cases empty : tag.toNat = 0
  · rw [if_pos empty, if_pos (Or.inl empty), if_neg (by omega : tag.toNat ≠ 255),
      if_pos (by omega : tag.toNat < 253)]
    unfold Native.finishPrefix
    rw [guard, if_neg (fun h => h.1 empty)]
    rfl
  by_cases bad : tag.toNat = 255
  · rw [if_neg empty, if_neg (fun h => h bad), if_pos (Or.inr bad), if_pos bad]
    rfl
  simp only [empty, if_false, bad, ne_eq, not_false_eq_true, if_true, or_self]
  by_cases small : tag.toNat < 253
  · rw [if_pos (by omega : 252 ≥ tag.toNat), if_pos small, if_pos small]
    apply write
    rw [plain rest empty (by omega)]
    rfl
  rw [if_neg (by omega : ¬252 ≥ tag.toNat), if_neg small, if_neg small]
  by_cases mark : tag.toNat = 253
  · rw [if_pos mark, if_pos mark, mark]
    exact short_eq rest record out room
  · rw [if_neg mark, if_neg mark, show tag.toNat = 254 by omega]
    exact long_eq rest record out room

/-- Complete sequence of reads and writes, including partial updates on
failure. A null pointer stops the helper before it reads the length. -/
def events (body : List Byte) (ptr tape base : Nat) : List Event :=
  .read 8 ptr base ::
    if base = 0 then [] else
    .read 8 (ptr+8) body.length ::
      if body.length ≥ 4000000 then [] else
      match body with
      | [] => []
      | tag::rest =>
        .write 8 ptr (base+1) :: .write 8 (ptr+8) rest.length :: .read 1 base tag.toNat ::
          tagEvents ptr tape base tag.toNat rest

private theorem limit_eq (len : Nat) (fits : len < 2^64) :
    let limit := sx 32 (0xffc2f * 4096)
    rv.plus len (rv.plus limit 0x700) < rv.plus limit 0x701 ↔ len = 0 ∨ len ≥ 4000000 := by
  dsimp only
  rw [show rv.plus (sx 32 (0xffc2f*4096)) 0x700 = 2^64-4000000 by decide,
    show rv.plus (sx 32 (0xffc2f*4096)) 0x701 = 2^64-3999999 by decide]
  change add _ _ < _ ↔ _
  unfold add
  omega

/-- In the non-null case, the machine returns exactly the size of the
prefix accepted by the generated model or zero on failure. The room
bound includes the one-past pointer written to the input cursor. -/
theorem call_read_prefix (r : Registers) (body : List Byte) {ptr tape base : Nat}
    (record : ptr+16 ≤ 2^64) (out : tape+8 ≤ 2^64) (room : base+body.length < 2^64) :
    (call readPrefixBytes 81 ptr tape r).matches (events body ptr tape base)
      (if base = 0 then 0 else ((Native.readPrefix body).map Prefix.size).getD 0) := by
  rw [call, execute]
  change (effects rv ptr tape).matches _ (if base = 0 then 0 else value (Native.readPrefix body))
  have p : rv.plus ptr 0 = ptr := add_fit (by omega : ptr+0 < 2^64)
  have b : rv.plus base 0 = base := add_fit (by omega : base+0 < 2^64)
  have l : rv.plus ptr 8 = ptr+8 := add_fit (by omega : ptr+8 < 2^64)
  rw [effects, initial, events.eq_def, p, l]
  apply read (by omega : base < 2^64)
  by_cases null : base = 0
  · rw [if_pos null, if_pos null, if_pos null, null]; rfl
  rw [if_neg null, if_neg null, if_neg null]
  apply read (by omega : body.length < 2^64)
  simp only [limit_eq body.length (by omega)]
  unfold Native.readPrefix
  rw [guard]
  by_cases large : body.length ≥ 4000000
  · rw [if_pos (Or.inr large), if_pos large, if_neg (Nat.not_lt.mpr large : ¬body.length < Native.maximum)]
    rfl
  rw [if_neg large, if_pos (Nat.lt_of_not_ge large : body.length < Native.maximum)]
  cases body with
  | nil =>
    rw [if_pos (Or.inl (show ([] : List Byte).length = 0 from rfl))]
    rfl
  | cons tag rest =>
    rw [List.length_cons] at room large
    have len : rv.plus (rest.length+1) (2^64-1) = rest.length := by
      change add _ _ = _
      unfold add
      omega
    have next : rv.plus base 1 = base+1 := add_fit (by omega : base+1 < 2^64)
    simp only [List.length_cons, b, len, next, if_neg (by omega : ¬(rest.length+1 = 0 ∨
      rest.length+1 ≥ 4000000))]
    apply write
    apply write
    apply read tag.isLt
    exact tag_eq tag rest record out (by omega)

end RegScript.RVPrefix
