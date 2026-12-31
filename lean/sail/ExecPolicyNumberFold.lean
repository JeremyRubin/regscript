import ExecPolicyNumberCode

/-! A numeric read checks the exact width before loading either
  one or eight bytes. The same proof applies in all three stack frames. -/
namespace RegScript.RV64.SailProof.PolicyOp.Number

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

theorem joined (a : Nat) (b : UInt8) :
    rv.join (rv.left a.toUInt64.toNat 8) b.toNat = (a*256+b.toNat).toUInt64.toNat := by
  change (((a%2^64) <<< 8) % 2^64 ||| b.toNat) = (a*2^8+b.toNat) % 2^64
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (show b.toNat < 2^8 from b.toNat_lt),
    Nat.or_mod_two_pow, Nat.mod_eq_of_lt (show b.toNat < 2^64 by have := b.toNat_lt; omega),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod]

private theorem gather.value (w : Registers) (p : Nat) (a b c d e f g h : UInt8) :
    let t := gather rv w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
    rv.join (t 11) (t 10) = (VM.unsigned [a,b,c,d,e,f,g,h]).toUInt64.toNat := by
  have fields (op : Alu) :
      let t := gather op w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
      let gh := op.join (op.left g.toNat 8) h.toNat
      let ef := op.join (op.left f.toNat 16) (op.left e.toNat 24)
      let cd := op.join (op.left d.toNat 32) (op.left c.toNat 40)
      op.join (t 11) (t 10) =
        op.join (op.join (op.join gh ef) (op.join cd (op.left b.toNat 48))) (op.left a.toNat 56) := rfl
  have flip (x y : Nat) : rv.join x y = y ||| x := Nat.or_comm _ _
  have merge (x k y : Nat) (fits : x * 2^k < 2^64) (small : y < 2^k) :
      rv.left x k ||| y = x * 2^k + y := by
    rw [Pack.octets.shift fits]
    exact Pack.octets.join small
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  have := e.toNat_lt
  have := f.toNat_lt
  have := g.toNat_lt
  have := h.toNat_lt
  dsimp only
  rw [fields rv, Pack.octets.unsigned]
  simp only [flip, Nat.or_assoc]
  rw [Nat.or_comm h.toNat]
  rw [merge _ 8 _ (by omega) (by omega), merge _ 16 _ (by omega) (by omega),
    merge _ 24 _ (by omega) (by omega), merge _ 32 _ (by omega) (by omega),
    merge _ 40 _ (by omega) (by omega), merge _ 48 _ (by omega) (by omega),
    merge _ 56 _ (by omega) (by omega)]
  rw [show ∀ x : Nat, x.toUInt64.toNat = x%2^64 from fun _ => rfl]
  omega

structure Input (domain : Nat → Prop) (sp slot : Nat) (m : RAM) (p : Nat) (xs : Bytes) : Prop where
  top : sp+slot+16 < 2^64
  mapped : Mapped domain 16 (sp+slot)
  pointer : readLE m 8 (sp+slot) = p
  size : readLE m 8 (sp+(slot+8)) = xs.length
  value : SourceOp.Borrow domain m p xs

def Converted (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (w : Registers) (site : Site) (m : RAM) : Option UInt64 → Prop
  | none => ∃ n t, Preserved w t ∧ Link.AtPC text domain s n site.fail t m
  | some x => ∃ n t, Preserved w t ∧ Link.AtPC text domain s n site.done (put t site.reg x.toNat) m

variable {domain : Nat → Prop} {w t : Registers} {m : RAM} {s : Cpu} {text : List Nat}
  {site : Site} {fuel p : Nat} {xs : Bytes}

private theorem ReadCode.loadWord (code : ReadCode (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site.wide+3) t m)
    (saved : Preserved w t) (input : Input domain (w 2) site.span m p xs) (len : xs.length = 8) :
    Converted text domain s w site m (some (VM.unsigned xs.reverse).toUInt64) := by
  obtain ⟨h,g,f,e,d,c,b,a,rfl⟩ := Pack.octets.split len
  have held (op : Alu) (p a b c d e f g h : Nat) :
      Preserved w (gather op t p a b c d e f g h) := by
    unfold gather
    iterate 22 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact saved
  refine ⟨fuel+24, _, held rv p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.word]
  have := input.top
  -- Only the stack address is read from the caller's register file.
  change Link.Reaches domain (Pack.octets .number rv (t 2) site.span _) m _
  rw [saved 2 rfl]
  refine Pack.octets.load (by omega) (fun i lo hi => input.mapped i lo (by omega))
    input.pointer input.value ?_
  dsimp only
  rw [gather.value]
  exact Link.Reaches.tail _ _ _ _

private theorem ReadCode.loadByte (code : ReadCode (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site.single+3) t m)
    (saved : Preserved w t) (input : Input domain (w 2) site.span m p xs) (len : xs.length = 1) :
    Converted text domain s w site m (some (VM.unsigned xs.reverse).toUInt64) := by
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp len
  refine ⟨fuel+2, _, saved.trans (.put_reg t 10 p rfl), ?_⟩
  have := input.top
  have room : p+1 < 2^64 := input.value.room
  apply hit.then_segment image (by decide)
  rw [code.byte, saved 2 rfl, show rv.plus (w 2) site.span = w 2+site.span from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => input.mapped i lo (by omega)) input.pointer ?_
  rw [show rv.plus p 0 = p+0 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load input.value.mapped (input.value.bytes 0 b rfl) ?_
  rw [show (VM.unsigned [b].reverse).toUInt64.toNat = b.toNat by
    have := b.toNat_lt
    simp only [List.reverse_singleton, VM.unsigned, List.foldl_cons, List.foldl_nil, Nat.zero_mul,
      Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.tail _ _ _ _

theorem ReadCode.read (wide : Bool) (code : ReadCode (loadLinked text 0) site)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if wide then site.wide else site.single) t m)
    (saved : Preserved w t) (input : Input domain (w 2) site.span m p xs) :
    Converted text domain s w site m
      (if xs.length = (if wide then 8 else 1) then some (VM.unsigned xs.reverse).toUInt64 else none) := by
  let width := if wide then 8 else 1
  let atSite := if wide then site.wide else site.single
  let u := put (put t 10 xs.length) 11 width
  have held : Preserved w u := (saved.trans (.put_reg _ _ _ rfl)).trans (.put_reg _ _ _ rfl)
  have := input.top
  have step : Link.AtPC text domain s (fuel+3)
      (if xs.length ≠ width then site.fail else atSite+3) u m := by
    apply hit.then_segment image (by decide)
    have trace : runSegment (loadLinked text 0) rv 3 atSite t =
        .read 8 (rv.plus (t 2) (site.span+8)) fun len =>
          let v := put (put t 10 len) 11 width
          if len ≠ width then .tail (address site.fail) v else .tail (address (atSite+3)) v := by
      cases wide
      · exact code.length t
      exact code.width t
    rw [trace, saved 2 rfl, show rv.plus (w 2) (site.span+8) = w 2+(site.span+8) from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => input.mapped i (by omega) (by omega)) input.size ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  change Converted _ _ _ _ _ _ (if xs.length = width then _ else _)
  by_cases valid : xs.length = width
  · rw [if_pos valid]
    rw [if_neg (fun ne => ne valid)] at step
    cases wide
    · exact code.loadByte image step held input valid
    exact code.loadWord image step held input valid
  rw [if_neg valid]
  rw [if_pos valid] at step
  exact ⟨_, _, held, step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Number
