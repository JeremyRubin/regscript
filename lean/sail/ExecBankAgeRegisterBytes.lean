import ExecBankAgeRegisterCode
import SourceBorrow
import RegScript.SLHFields

/-! The linked gather reads a three-byte prefix, appends two
  two-byte groups, then appends the low byte. No leading-zero
  restriction applies to a register age. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel p len id op pool reg workspace width : Nat}
  {tag : UInt8} {xs : Bytes}

open PolicyOp.Pack (octets)

private theorem pair (x : Nat) (y z : UInt8) (bound : x < 2^48) :
    rv.join (rv.left x 16) (rv.join (rv.left y.toNat 8) z.toNat) =
      (x*256+y.toNat)*256+z.toNat := by
  have := y.toNat_lt
  have := z.toNat_lt
  rw [octets.shift (by omega),octets.shift (by omega),
    octets.join (k := 8) z.toNat_lt,octets.join (k := 16) (by omega)]
  omega

private theorem gather.value (w : Registers) (p : Nat) (a b c d e f g h : UInt8) :
    gather rv w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat 11 =
      VM.unsigned [a,b,c,d,e,f,g,h] := by
  have fields (alu : Alu) :
      let u := gather alu w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
      let abc := alu.join (alu.join (alu.left a.toNat 16) (alu.left b.toNat 8)) c.toNat
      let abcde := alu.join (alu.left abc 16) (alu.join (alu.left d.toNat 8) e.toNat)
      let abcdefg := alu.join (alu.left abcde 16) (alu.join (alu.left f.toNat 8) g.toNat)
      u 11 = alu.join (alu.left abcdefg 8) h.toNat := rfl
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  have := e.toNat_lt
  have := f.toNat_lt
  have := g.toNat_lt
  have first : rv.join (rv.join (rv.left a.toNat 16) (rv.left b.toNat 8)) c.toNat =
      (a.toNat*256+b.toNat)*256+c.toNat := by
    rw [octets.shift (by omega),octets.shift (by omega),octets.join (k := 16) (by omega),
      show a.toNat*2^16+b.toNat*2^8 = (a.toNat*256+b.toNat)*2^8 by omega,
      octets.join (k := 8) c.toNat_lt]
  have output := fields rv
  dsimp only at output
  rw [output,first,pair _ d e (by omega),pair _ f g (by omega),
    octets.shift (by omega),octets.join (k := 8) h.toNat_lt,octets.unsigned]

private theorem gather.live (alu : Alu) (p a b c d e f g h : Nat)
    (data : Live domain v w pc m id op pool) :
    Live domain v (gather alu w p a b c d e f g h) pc m id op pool := by
  unfold gather
  iterate 23 refine Live.put ?_ _ _ (by decide)
  exact data

theorem RegisterCode.gatherBytes (code : RegisterCode (loadLinked text 0) start)
    (write : StoreCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+486) w m)
    (data : Live domain v w pc m id op pool) (ptr : readLE m 8 (base v+16) = p)
    (value : SourceOp.Borrow domain m p xs) (size : xs.length = 8) :
    Ready text domain s v pc start id op pool (VM.unsigned xs) m := by
  have := data.stack.top
  have := data.stack.fits 2
  have fit : VM.unsigned xs < 2^64 := by
    have bound := VM.unsigned_lt xs
    rw [size] at bound
    exact bound
  have room := value.room
  rw [size] at room
  have mapped (i : Nat) (ok : i < 8) : Mapped domain 1 (p + i) :=
    fun j lo hi => value.mapped j (by omega) (by omega)
  have offset (i : Nat) (ok : i < 8) : rv.plus p i = p + i := Nat.mod_eq_of_lt (by omega)
  obtain ⟨a,b,c,d,e,f,g,h,rfl⟩ := octets.split size
  let u := gather rv w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
  have next : Link.AtPC text domain s (fuel+24) (start+195) u m := by
    apply hit.then_segment image (by decide)
    rw [code.bytes,octets,data.sp,show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.stack.mapped i (by omega) (by omega)) ptr ?_
    rw [offset 0 (by decide)]
    refine Link.Reaches.load (mapped 0 (by decide)) (value.bytes 0 a rfl) ?_
    rw [offset 1 (by decide)]
    refine Link.Reaches.load (mapped 1 (by decide)) (value.bytes 1 b rfl) ?_
    rw [offset 2 (by decide)]
    refine Link.Reaches.load (mapped 2 (by decide)) (value.bytes 2 c rfl) ?_
    rw [offset 3 (by decide)]
    refine Link.Reaches.load (mapped 3 (by decide)) (value.bytes 3 d rfl) ?_
    rw [offset 4 (by decide)]
    refine Link.Reaches.load (mapped 4 (by decide)) (value.bytes 4 e rfl) ?_
    rw [offset 5 (by decide)]
    refine Link.Reaches.load (mapped 5 (by decide)) (value.bytes 5 f rfl) ?_
    rw [offset 6 (by decide)]
    refine Link.Reaches.load (mapped 6 (by decide)) (value.bytes 6 g rfl) ?_
    rw [offset 7 (by decide)]
    refine Link.Reaches.load (mapped 7 (by decide)) (value.bytes 7 h rfl) ?_
    exact Link.Reaches.tail _ _ _ _
  exact write.finish image next (gather.live _ _ _ _ _ _ _ _ _ _ data)
    (gather.value _ _ _ _ _ _ _ _ _ _) fit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
