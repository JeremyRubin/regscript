import ExecSighashProbe
import Link.ServiceCall

/-! A SIGHASH cache miss exposes only the selected 32-byte slot to
  the host. The corresponding mask bit is published after success. -/
namespace RegScript.RV64.SailProof.BaseOp.Sighash

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open WalkBatch.Preflight.Replay CSource.Sighash

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc start fuel table : Nat} {flag : UInt8} {i : Fin 7}
  {c : Cache} {site : UInt32} {svc : Link.Services} {reply : Bytes}

theorem CacheCode.invoke (code : CacheCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+538) w m)
    (live : Live domain v w pc m i)
    (flagByte : w 14 = flag.toNat) (position : w 12 = rv.signed 32 site.toNat)
    (mapped : Mapped domain 360 (v 10)) (room : v 10+360 ≤ 2^64)
    (pointer : readLE m 8 (v 10+8) = table)
    (space : table+72 ≤ 2^64) (area : Mapped domain 72 table)
    (user : readLE m 8 table = svc.user)
    (target : readLE m 8 (table+32) = address svc.sighashPC) :
    let reply := (svc.context.sighash site.toNat flag).getD []
    ∃ u, Live domain v u pc m i ∧
      Link.AtPC text domain s (fuel+9) svc.sighashPC u m ∧
      Link.ServiceCall svc domain u m (start+547) svc.sighashPC (decide (reply.length = 32))
        (Link.outputRAM m (SighashCache.slot v i) 32 reply) := by
  intro reply
  let r := put (put w 10 table) 15 (address svc.sighashPC)
  have check : Link.AtPC text domain s (fuel+3) (start+541) r m := by
    apply hit.then_segment image (by decide)
    rw [code.table, live.machine,
      show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => mapped j (by omega) (by omega)) pointer ?_
    rw [show rv.plus table 32 = table+32 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => area j (by omega) (by omega)) target ?_
    dsimp only
    rw [if_neg (show address svc.sighashPC ≠ 0 by unfold address origin; omega)]
    exact Link.Reaches.tail _ _ _ _
  let u := request rv r svc.user start
  refine ⟨u, ⟨?_, live.machine, live.dest, live.index, live.mask⟩, ?_, ?_⟩
  · unfold u request r
    iterate 8 refine Frame.put ?_ _ _ (by decide)
    exact live.toFrame
  · have word : address svc.sighashPC < 2^64 := by
      rw [← target]
      exact read_fits _ _ _
    have align : address svc.sighashPC % 4 = 0 := by unfold address origin; omega
    apply check.then_segment (k := 6) image (by decide)
    rw [code.invokeHost, show r 10 = table from rfl,
      show rv.plus table 0 = table from Nat.mod_eq_of_lt (by omega),
      show r 15 = address svc.sighashPC from rfl, target_aligned word align]
    refine Link.Reaches.load (fun j lo hi => area j lo (by omega)) user ?_
    rw [dispatch_zero]
    exact Link.Reaches.tail _ _ _ _
  have out : u 13 = SighashCache.slot v i := slotAddress live.machine live.index room
  have zext : rv.mask (w 14) 255 = flag.toNat := by
    rw [flagByte]
    exact (Nat.and_two_pow_sub_one_eq_mod flag.toNat 8).trans (Nat.mod_eq_of_lt flag.toNat_lt)
  have := SighashCache.slot.bounds v i
  rw [← out]
  exact .sighash (site := site) (flag := flag) rfl rfl zext position
    (by omega) (fun j lo hi => mapped j (by omega) (by omega))

private theorem Live.restore (live : Live domain v w pc m i) (held : Restores w t)
    (written : Link.outputRAM m (SighashCache.slot v i) 32 reply a) (above : v 2 ≤ v 10) :
    Live domain v t pc a i := by
  refine ⟨⟨live.stack, (held 2 (by decide) rfl).trans live.sp, ?_, ?_⟩,
    (held 8 (by decide) rfl).trans live.machine, (held 9 (by decide) rfl).trans live.dest,
    (held 19 (by decide) rfl).trans live.index, (held 18 (by decide) rfl).trans live.mask⟩
  · intro j quiet sp outside
    exact (held j (by rintro rfl; exact outside (by decide)) quiet).trans
      (live.fixed j quiet sp outside)
  intro x mem
  have := slots.inside x mem
  have := live.stack.top
  have := SighashCache.slot.bounds v i
  exact (read_same _ _ (fun k lo hi => written.1 k (by omega))).trans (live.stored x mem)

theorem CacheCode.resume (code : CacheCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (live : Live domain v w pc m i) (cache : SighashCache domain v m c)
    (ready : Ready s t (ptr (start+547))) (mem : Covers s a domain) (held : Restores w t)
    (status : t 10 = (decide (reply.length = 32)).toNat)
    (written : Link.outputRAM m (SighashCache.slot v i) 32 reply a)
    (above : v 2 ≤ v 10) (mapped : Mapped domain 360 (v 10)) (room : v 10+360 ≤ 2^64) :
    if reply.length = 32 then
      let z := SighashCache.publishRAM v a (c.mask ||| bit i)
      ∃ u, Live domain v u pc z i ∧ Link.AtPC text domain s 5 (start+509) u z
    else PolicyOp.Answer text domain s v pc a false := by
  have active := live.restore held written above
  have branch : Link.AtPC text domain s 1
      (if t 10 = 0 then start+826 else start+548) t a := by
    apply image.segment (by decide) ready mem
    rw [code.status]
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i ok
  · have yes : t 10 = 1 := by simp [status, ok]
    rw [yes, if_neg (by decide)] at branch
    let val := rv.join c.mask.toNat (bit i).toNat
    let u := put (put t 10 c.mask.toNat) 10 val
    have byte : rv.byte val = (c.mask ||| bit i).toNat := by
      change (c.mask.toNat ||| (bit i).toNat)%256 = _
      rw [← UInt8.toNat_or]
      exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)
    refine ⟨u, ⟨?_, active.machine, active.dest, active.index, active.mask⟩, ?_⟩
    · have frame := (active.toFrame.put 10 c.mask.toNat (by decide)).put 10 val (by decide)
      exact frame.keep (fun _ _ => rfl) (fun k _ hi =>
        SighashCache.publishRAM.writes _ _ _ _ (by omega))
    apply branch.then_segment (k := 4) image (by decide)
    rw [code.publish, active.machine, active.mask,
      show rv.plus (v 10) 100 = v 10+100 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun j lo hi => mapped j (by omega) (by omega))
      (cache.outputMask written) (.store byte (.tail _ _ _ _))
  have no : t 10 = 0 := by simp [status, ok]
  rw [if_pos no] at branch
  obtain ⟨_, saved, result, done⟩ := active.toFrame.finish layout image branch
  exact ⟨_, _, saved, result.trans no, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
