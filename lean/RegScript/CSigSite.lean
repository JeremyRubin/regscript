import RegScript.Execute

namespace RegScript.VM.CSigSite

@[export regscript_append_site_byte]
def appendByte (w : UInt32) (b : UInt8) : UInt32 := w * 256 + b.toUInt32

set_option maxRecDepth 4000 in
theorem word_correct (v : Bytes) (fits : v.length ≤ 4) :
    (v.foldl appendByte 0).toNat = unsigned v := by
  have aux (xs : Bytes) (w : UInt32) (digits : Nat) (hw : w.toNat < 256^digits)
      (limit : digits + xs.length ≤ 4) :
      (xs.foldl appendByte w).toNat = xs.foldl (fun n b => n * 256 + b.toNat) w.toNat := by
    induction xs generalizing w digits with
    | nil => rfl
    | cons b rest ih =>
      have hb := b.toNat_lt
      have bound : w.toNat * 256 + b.toNat < 256^(digits+1) := by
        rw [Nat.pow_succ]
        omega
      have count : digits + 1 ≤ 4 := by simp at limit; omega
      have fit : 256^(digits+1) ≤ 2^32 := Nat.pow_le_pow_right (by decide) count
      have nextWord : (appendByte w b).toNat = w.toNat * 256 + b.toNat := by
        simp [appendByte, UInt32.toNat_add, UInt32.toNat_mul,
          Nat.mod_eq_of_lt (show w.toNat * 256 < 2^32 by omega),
          Nat.mod_eq_of_lt (show w.toNat * 256 + b.toNat < 2^32 by omega)]
      simp only [List.foldl_cons]
      have tailBound : digits + 1 + rest.length ≤ 4 := by simp at limit; omega
      rw [ih (appendByte w b) (digits + 1) (nextWord ▸ bound) tailBound, nextWord]
  exact aux v 0 0 (by decide) (by simpa using fits)

theorem scalar_step (ctx : Context) (frame : ExecFrame) (offset : Nat) (st : Machine)
    (sel : UInt8) (ordinary : sel ≠ 0xff) :
    policy ctx frame offset 0 [0x1b,sel] st = (do
      let bytes ← st.source frame.ordinals.head? sel
      guard (bytes.length ≤ 4)
      return {st with site := (bytes.foldl appendByte 0).toNat}) := by
  simp [policy, guard]
  cases st.source frame.ordinals.head? sel with
  | none => rfl
  | some bytes =>
    by_cases h : bytes.length ≤ 4 <;> simp [h, word_correct, failure, Alternative.failure]

@[export regscript_site_charge]
def siteCharge (length : UInt32) : UInt32 := (length + 7) / 8

theorem siteCharge_correct (length : UInt32) (limit : length.toNat ≤ 4000000) :
    (siteCharge length).toNat = units length.toNat := by
  simp [siteCharge, units, UInt32.toNat_add,
    Nat.mod_eq_of_lt (show length.toNat + 7 < 2 ^ 32 by omega)]

/-- HERE debits the original leaf length and requires a representable index. -/
theorem here_step (ctx : Context) (f : ExecFrame) (off : Nat) (st : Machine) :
    policy ctx f off 0 [0x1b,0xff] st = (do
      let paid ← st.debit (units f.byteLength)
      let site ← f.siteAt off
      guard (site < 0xffffffff)
      return {paid with site}) := rfl

theorem save_step (ctx : Context) (f : ExecFrame) (off : Nat) (st : Machine) (reg : UInt8) :
    policy ctx f off 0 [0x1b,0xfe,reg] st = (do
      guard (reg.toNat < 15)
      let paid ← st.debit (units f.byteLength)
      let site ← f.siteAt off
      guard (site < 0xffffffff)
      ({paid with site}).write reg.toNat (bigEndian site 4)) := by
  simp [policy, selectHere, Option.bind_assoc, guard]

/-- Both counts are arbitrary. A site in the second arm follows the IF
and its true arm, even when the false arm executes. -/
def nestedCode (outer inner : UInt8) (args : Bytes) : List Wire.Instr :=
  [.loop outer (12 + args.length) [.loop inner (9 + args.length) [
    .branch 0 [.op 11 0xb0 [0x1e,0]] [.op 14 0xb0 args]]]]

theorem nested_index (outer inner : UInt8) (args : Bytes) (a b : Nat) :
    (ExecFrame.mk (nestedCode outer inner args) (15 + args.length) [b,a]).siteAt 14 =
      some (a * ((inner.toNat + 1) * 3) + (b * 3 + 2)) := by rfl

theorem scan_here (outer inner : UInt8) :
    Wire.scan [0x50, outer, 14, 0x50, inner, 11, 0xb0, 0x14, 0, 3, 3,
      0xb0, 0x1e, 0, 0xb0, 0x1b, 0xff] = .program (nestedCode outer inner [0x1b,0xff]) := by rfl

theorem scan_save (outer inner dst : UInt8) :
    Wire.scan [0x50, outer, 15, 0x50, inner, 12, 0xb0, 0x14, 0, 3, 4,
      0xb0, 0x1e, 0, 0xb0, 0x1b, 0xfe, dst] = .program (nestedCode outer inner [0x1b,0xfe,dst]) := by rfl

@[export regscript_nested_site]
def nestedSite (inner a b : UInt8) : UInt64 :=
  (2 + 3 * b.toUInt64) + (3 * (inner.toUInt64 + 1)) * a.toUInt64

theorem nestedSite_correct (inner a b : UInt8) :
    (nestedSite inner a b).toNat = a.toNat * ((inner.toNat + 1) * 3) + (b.toNat * 3 + 2) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hi := inner.toNat_lt
  have small : 3 * (inner.toNat + 1) * a.toNat ≤ (3 * 256) * 255 :=
    Nat.mul_le_mul (by omega) (by omega)
  simp [nestedSite, UInt64.toNat_add, UInt64.toNat_mul,
    Nat.mod_eq_of_lt (show 3 * b.toNat < 2^64 by omega),
    Nat.mod_eq_of_lt (show 2 + 3 * b.toNat < 2^64 by omega),
    Nat.mod_eq_of_lt (show inner.toNat + 1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show 3 * (inner.toNat + 1) < 2^64 by omega),
    Nat.mod_eq_of_lt (show 3 * (inner.toNat + 1) * a.toNat < 2^64 by omega),
    Nat.mod_eq_of_lt (show 2 + 3 * b.toNat + 3 * (inner.toNat + 1) * a.toNat < 2^64 by omega)]
  rw [Nat.mul_comm 3 (inner.toNat + 1), Nat.mul_comm _ a.toNat, Nat.mul_comm 3 b.toNat]
  omega

end RegScript.VM.CSigSite
