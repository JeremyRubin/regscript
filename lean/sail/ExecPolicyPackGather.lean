import ExecPolicyPackCompactBytes
import RegScript.SLHFields

/-! PACK and indexed bank reads use the same eight-byte assembly tree. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem octets.assemble (a b c d e f g h : UInt8) :
      let abc := rv.join (rv.join (rv.left b.toNat 8) (rv.left a.toNat 16)) c.toNat
      let de := rv.join (rv.left d.toNat 24) (rv.left e.toNat 16)
      let fg := rv.join (rv.left f.toNat 8) g.toNat
      rv.join (rv.left (rv.join fg (rv.join (rv.left abc 32) de)) 8) h.toNat =
        VM.unsigned [a,b,c,d,e,f,g,h] := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  have := e.toNat_lt
  have := f.toNat_lt
  have := g.toNat_lt
  have := h.toNat_lt
  let top := (a.toNat*256+b.toNat)*256+c.toNat
  let mid := top*65536+d.toNat*256+e.toNat
  let low := f.toNat*256+g.toNat
  have flip (x y : Nat) : rv.join x y = rv.join y x := Nat.or_comm _ _
  have trio :
      rv.join (rv.join (rv.left b.toNat 8) (rv.left a.toNat 16)) c.toNat = top := by
    rw [flip (rv.left b.toNat 8), octets.shift (by omega), octets.shift (by omega),
      octets.join (k := 16) (by omega),
      show a.toNat*2^16+b.toNat*2^8 = (a.toNat*256+b.toNat)*2^8 by omega,
      octets.join (k := 8) c.toNat_lt]
  have middle : rv.join (rv.left top 32) (rv.join (rv.left d.toNat 24) (rv.left e.toNat 16)) =
      mid*2^16 := by
    unfold mid top
    rw [octets.shift (by omega), octets.shift (by omega), octets.shift (by omega),
      octets.join (k := 24) (by omega), octets.join (k := 32) (by omega)]
    omega
  have pair : rv.join (rv.left f.toNat 8) g.toNat = low := by
    rw [octets.shift (by omega), octets.join (k := 8) g.toNat_lt]
  dsimp only
  rw [trio, middle, pair, flip low, octets.join (k := 16) (by unfold low; omega),
    octets.shift (by unfold low mid top; omega), octets.join (k := 8) h.toNat_lt, octets.unsigned]
  unfold mid top low
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
