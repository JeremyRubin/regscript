import ExecSighashCacheCode
import RegScript.Base
import RegScript.CSource.Site.Cache

/-! A positioned SIGHASH subtracts the original program base and both
  instruction bytes from the advanced reader. LW and ADDIW compare the
  same sign-extended 32-bit position, including the all-ones sentinel. -/
namespace RegScript.RV64.SailProof.BaseOp.Sighash

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WalkBatch.Preflight.Replay CSource.Sighash

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel data pos program offset : Nat} {flag operand : UInt8}
  {c : Cache} {site : UInt32}

theorem atSite_site (c : Cache) (site : UInt32) : (c.atSite site).site = site := by
  unfold Cache.atSite
  split <;> simp_all

private theorem calculated (current : data+pos = program+offset+2) (room : program < 2^64) :
    rv.addWord (rv.minus (rv.plus data pos) program) (2^64-2) =
      rv.signed 32 offset.toUInt32.toNat := by
  simp only [rv, addw, add, sub, Nat.toUInt32_eq, UInt32.toNat_ofNat']
  have dvd : 2^32 ∣ (2^64 : Nat) := by decide
  have residual : data+pos+(2^64-program) = offset+2+2^64 := by omega
  have sum : offset+2+(2^64-2) = offset+2^64 := by omega
  have wrap (x y : Nat) : (x%2^64 + y)%2^32 = (x+y)%2^32 := by
    rw [← Nat.mod_mod_of_dvd (x%2^64 + y) dvd, Nat.mod_add_mod, Nat.mod_mod_of_dvd _ dvd]
  refine congrArg (sx 32) ?_
  rw [Nat.add_sub_assoc (Nat.le_of_lt room), Nat.mod_add_mod, residual, Nat.add_mod_right, wrap,
    sum, ← Nat.mod_mod_of_dvd (offset+2^64) dvd, Nat.add_mod_right, Nat.mod_mod_of_dvd _ dvd]

private theorem sentinel : rv.signed 32 (Nat.toUInt32 0xffffffff).toNat = 2^64-1 := by
  rw [UInt32.toNat_ofNat_of_lt' (by decide)]
  decide

private theorem positionWord (op : Alu) (w : Registers) (data pos program : Nat) :
    atPosition op w data pos program 12 =
      op.addWord (op.minus (op.plus data pos) program) (2^64-2) := rfl

private theorem low (site : UInt32) :
    rv.low (rv.signed 32 site.toNat) = site.toNat := by
  have := site.toNat_lt
  change sx 32 site.toNat % 2^32 = _
  unfold sx
  split <;> omega

private theorem signed_ne {a b : UInt32} (ne : a ≠ b) :
    rv.signed 32 a.toNat ≠ rv.signed 32 b.toNat :=
  fun eq => ne (UInt32.toNat_inj.mp ((low a).symm.trans ((congrArg rv.low eq).trans (low b))))

structure Located (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (site : UInt32) (flag : UInt8) : Prop extends ByteCaller domain v w pc m where
  position : w 12 = rv.signed 32 site.toNat
  flagByte : rv.mask (w 11) 255 = flag.toNat
  index : w 19 = (VM.CCrypto.sighashSlot flag).toNat

theorem CacheCode.positioned (code : CacheCode (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : if operand &&& 0x40 == 0 then
        w 12 = 2^64-1 ∧ Link.AtPC text domain s fuel (start+482) w m
      else Link.AtPC text domain s fuel (start+375) w m)
    (frame : ByteCaller domain v w pc m)
    (byte : rv.mask (w 11) 255 = flag.toNat) (index : w 19 = (VM.CCrypto.sighashSlot flag).toNat)
    (reader : Mapped domain 24 (v 11)) (readerRoom : v 11+24 ≤ 2^64)
    (machine : Mapped domain 352 (v 10)) (room : v 10+352 ≤ 2^64)
    (basePtr : readLE m 8 (v 11) = data) (cursor : readLE m 8 (v 11+16) = pos)
    (origin : readLE m 8 (v 10+72) = program)
    (current : data+pos = program+offset+2) :
    ∃ u n, Located domain v u pc m (VM.codePosition offset operand).toUInt32 flag ∧
      Link.AtPC text domain s n (start+482) u m := by
  unfold VM.codePosition
  split <;> rename_i mode
  · rw [if_pos mode] at hit
    refine ⟨_, _, ⟨frame, ?_, byte, index⟩, hit.2⟩
    exact hit.1.trans sentinel.symm
  rw [if_neg mode] at hit
  have fits : program < 2^64 := by rw [← origin]; exact read_fits _ _ _
  refine ⟨atPosition rv w data pos program, fuel+7, ⟨⟨?_,frame.machine,frame.dest,frame.reader⟩,
    (positionWord rv w data pos program).trans (calculated current fits), byte, index⟩, ?_⟩
  · unfold atPosition
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact frame.toFrame
  apply hit.then_segment image (by decide)
  rw [code.position, frame.reader, frame.machine,
    show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 72 = v 10+72 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => reader i lo (by omega)) basePtr ?_
  refine Link.Reaches.load (fun i lo hi => reader i (by omega) (by omega)) cursor ?_
  exact Link.Reaches.load (fun i lo hi => machine i (by omega) (by omega)) origin
    (.tail _ _ _ _)

theorem CacheCode.select (code : CacheCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+482) w m)
    (live : Located domain v w pc m site flag)
    (old : SighashCache domain v m c) (above : v 2 ≤ v 10)
    (mapped : Mapped domain 352 (v 10)) (room : v 10+352 ≤ 2^64) :
    let a := SighashCache.selectRAM v m c site
    ∃ u n, Located domain v u pc a site flag ∧ u 10 = (c.atSite site).mask.toNat ∧
      Link.AtPC text domain s n (start+489) u a := by
  let r := put w 10 (rv.signed 32 c.site.toNat)
  have test : Link.AtPC text domain s (fuel+2)
      (if rv.signed 32 c.site.toNat ≠ rv.signed 32 site.toNat then start+486 else start+484)
      r m := by
    apply hit.then_segment image (by decide)
    rw [code.compare, live.machine,
      show rv.plus (v 10) 88 = v 10+88 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) old.site ?_
    dsimp only
    rw [show put w 10 (rv.signed 32 c.site.toNat) 10 = rv.signed 32 c.site.toNat from rfl,
      live.position]
    split <;> exact Link.Reaches.tail _ _ _ _
  have saved := live.toFrame.put 10 (rv.signed 32 c.site.toNat) (by decide)
  have addr : rv.plus (r 8) 92 = v 10+92 :=
    (congrArg (rv.plus · 92) live.machine).trans (Nat.mod_eq_of_lt (by omega))
  dsimp only [SighashCache.selectRAM, Cache.atSite]
  by_cases eq : site = c.site
  · subst site
    rw [if_neg (by simp)] at test
    simp only
    refine ⟨put r 10 c.mask.toNat, fuel+2+2, ⟨⟨saved.put 10 _ (by decide), live.machine,
      live.dest, live.reader⟩, live.position, live.flagByte, live.index⟩, rfl, ?_⟩
    apply test.then_segment image (by decide)
    rw [code.matchesSite, addr]
    exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) old.mask
      (.tail _ _ _ _)
  rw [if_pos (signed_ne (Ne.symm eq))] at test
  simp only [if_neg eq]
  let a := storeLE (storeLE m 4 (v 10+88) site.toNat) 1 (v 10+92) 0
  have kept : Frame domain v r pc a :=
    saved.keep (fun _ _ => rfl) (fun k _ hi => by
      unfold a
      rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)])
  refine ⟨put r 10 0, fuel+2+3, ⟨⟨kept.put 10 _ (by decide), live.machine, live.dest,
    live.reader⟩, live.position, live.flagByte, live.index⟩, rfl, ?_⟩
  apply test.then_segment image (by decide)
  rw [code.reset, addr, show rv.plus (r 8) 88 = v 10+88 from
    (congrArg (rv.plus · 88) live.machine).trans (Nat.mod_eq_of_lt (by omega))]
  exact Link.Reaches.store ((congrArg rv.low live.position).trans (low _))
    (.store rfl (.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
