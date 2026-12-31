import ExecShaResumeCode
import ExecShaWord

/-! Reconstruct each big-endian state word and the little-endian saved byte count. Bits 61 through 63 are available before the low byte is joined. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

private theorem shift (x k : Nat) (ok : x*2^k < 2^64) : rv.left x k = x*2^k := by
  change (x <<< k)%2^64 = _
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt ok]

private theorem join (x y k : Nat) (lo : y < 2^k) :
    rv.join (x*2^k) y = x*2^k+y := by
  change x*2^k ||| y = _
  rw [← Nat.shiftLeft_eq,Nat.shiftLeft_add_eq_or_of_lt lo]

def readWord (op : Alu) (a b c d : Nat) :=
  op.low (op.join (op.left (op.join (op.join (op.left a 16) (op.left b 8)) c) 8) d)

theorem readWord_eq (a b c d : UInt8) :
    readWord rv a.toNat b.toNat c.toNat d.toNat =
      (VM.littleEndian [d,c,b,a]).toUInt32.toNat := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  have assoc (x y z : Nat) : rv.join (rv.join x y) z = rv.join x (rv.join y z) :=
    Nat.or_assoc _ _ _
  rw [readWord, assoc, shift a.toNat 16 (by omega), shift b.toNat 8 (by omega),
    join b.toNat _ 8 (by omega), join _ _ 16 (by omega),
    shift _ 8 (by omega), join _ _ 8 (by omega)]
  simp only [VM.littleEndian,List.foldr_cons,List.foldr_nil,Nat.toUInt32,UInt32.toNat_ofNat']
  change _ % 2^32 = _
  omega

def upper (op : Alu) (b c d e f g h : Nat) :=
  op.join (op.join (op.join (op.left b 8) (op.left c 16))
    (op.join (op.left d 24) (op.left e 32)))
    (op.join (op.join (op.left f 40) (op.left g 48)) (op.left h 56))

private theorem reorder (a b c d e f g h : Nat) :
    rv.join (rv.join (rv.join (rv.join b c) (rv.join d e)) (rv.join (rv.join f g) h)) a =
    rv.join h (rv.join g (rv.join f (rv.join e (rv.join d (rv.join c (rv.join b a)))))) := by
  simp only [rv]
  ac_rfl

theorem upper_eq (a b c d e f g h : UInt8) :
    let x := upper rv b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
    let count := VM.littleEndian [a,b,c,d,e,f,g,h]
    rv.join x a.toNat = count ∧ rv.right x 61 = count / 2^61 ∧ count < 2^64 := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  have := e.toNat_lt
  have := f.toNat_lt
  have := g.toNat_lt
  have := h.toNat_lt
  dsimp only
  have order : rv.join (upper rv b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat)
      a.toNat =
      rv.join (rv.left h.toNat 56) (rv.join (rv.left g.toNat 48) (rv.join (rv.left f.toNat 40)
        (rv.join (rv.left e.toNat 32) (rv.join (rv.left d.toNat 24) (rv.join (rv.left c.toNat 16)
          (rv.join (rv.left b.toNat 8) a.toNat)))))) := by
    unfold upper
    exact reorder _ _ _ _ _ _ _ _
  have top (x : Nat) (ok : x < 256) (y : Nat) :
      rv.right y 61 = rv.join y x / 2^61 := by
    change y >>> 61 = (y ||| x) / 2^61
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib,
      Nat.shiftRight_eq_div_pow x, Nat.div_eq_of_lt (show x < 2^61 by omega),Nat.or_zero]
  rw [top a.toNat a.toNat_lt,order]
  rw [shift b.toNat 8 (by omega),
    shift c.toNat 16 (by omega),
    shift d.toNat 24 (by omega),
    shift e.toNat 32 (by omega),
    shift f.toNat 40 (by omega),
    shift g.toNat 48 (by omega),
    shift h.toNat 56 (by omega),
    join b.toNat _ 8 (by omega),
    join c.toNat _ 16 (by omega),
    join d.toNat _ 24 (by omega),
    join e.toNat _ 32 (by omega),
    join f.toNat _ 40 (by omega),
    join g.toNat _ 48 (by omega),
    join h.toNat _ 56 (by omega)]
  simp only [VM.littleEndian,List.foldr_cons,List.foldr_nil]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
