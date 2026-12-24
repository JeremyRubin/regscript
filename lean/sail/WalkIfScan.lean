import WalkIfLengths

/-! Use the physical header, IF-only depth and selector byte to reach
  the checked arm lengths. The step is valid for any release directory. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Conditional

open Native.Scan

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start byte compact fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs rest wire : List UInt8} {fs : List Saved}
  {n pos yes no d addr : Nat} {cond : UInt8} {bytes : List Nat}
  {mid stop : Nat}
  {slot offset : Nat}

theorem depthEq {i j : Nat} (branches : i ≤ 32) (limited : j ≤ 4) :
    rv.subWord (rv.signed 32 (i+j)) (rv.signed 32 j) = i :=
  (show ∀ i : Fin 33, ∀ j : Fin 5,
    rv.subWord (rv.signed 32 (i.val+j.val)) (rv.signed 32 j.val) = i.val by decide +kernel)
    ⟨i, by omega⟩ ⟨j, by omega⟩

theorem Reader.selectorByte (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+233) w a)
    (live : Frame domain v pc w a) (input : OperandReader (v 12) p len a bs)
    (rd : w 12 = v 12) (mode : w 11 = v 11) :
    let z := localByte v len 23 bs a
    ∃ j, Frame domain v pc j z ∧ j 10 = (if bs.head?.isSome then 1 else 0) ∧
      Link.AtPC text domain s (fuel+6+12) (start+239) j z ∧
      OperandReader (v 12) p len z bs.tail ∧ j 8 = v 12 ∧ j 9 = v 11 ∧ j 18 = w 18 := by
  have call := r.prefix_.args rv w
  rw [Replay.direct_call r.prefix_.call] at call
  have step := hit.then_tail r.exit_.image (by decide) call
  let t := put (selector rv w) 1 (address (start+239))
  have ready : Frame domain v pc t a := by
    unfold t selector
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact live
  have := h.top
  have := h.room
  have := h.fits 2
  have reader : rv.plus (w 12) 0 = v 12 := by
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have out : t 11 = base v+23 := by
    change rv.plus (w 2) 23 = _
    rw [live.sp]; exact Nat.mod_eq_of_lt (by omega)
  have flag : t 9 = v 11 := by
    change rv.plus (w 11) 0 = _
    rw [mode]; exact Nat.mod_eq_of_lt (h.fits 11)
  obtain ⟨j, abi, frame, status, back, data⟩ :=
    ready.byte r.byte step (next := start+239) rfl reader out (by decide) h input
  exact ⟨j, frame, status, back, data, (abi 8 rfl).trans reader,
    (abi 9 rfl).trans flag, abi 18 rfl⟩

theorem Reader.readSelector (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+233) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : fs.length < 36) (fits : len < 2^32) (fields : ScanStack v a fs)
    (input : OperandReader (v 12) p len a bs) (rd : w 12 = v 12)
    (mode : w 11 = v 11) (scanning : v 11 ≠ 0) (room : ifs fs < 32) :
    ScanReply text domain s v pc a (Conditional.scan len fs bs) := by
  obtain ⟨j, frame, status, back, data, reader, flag, _⟩ :=
    r.selectorByte h hit live input rd mode
  have test := r.prefix_.test j
  rw [Conditional.scan.eq_def, if_neg (by omega)]
  cases bs with
  | nil =>
    change j 10 = 0 at status
    rw [if_pos status] at test
    exact r.reject (back.then_tail r.exit_.image (by decide) test) frame status
  | cons b rest =>
    change j 10 = 1 at status
    rw [if_neg (by omega)] at test
    have := h.room
    have := h.top
    have same : Outside v (localByte v len 23 (b::rest) a) a :=
      fun i away cursor => localByte.outside i (by omega) cursor
    have next := back.then_tail r.exit_.image (by decide) test
    apply ScanReply.before same.scanChanges
    exact r.firstSize h next frame stack apart small fits
      (scanStack fields (by omega) apart same) data reader flag scanning

theorem Reader.checkDepth {i j : Nat} (r : Reader text start byte compact)
    (hit : Link.AtPC text domain s fuel (start+228) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v)
    (branches : i ≤ 32) (limited : j ≤ 4) (rd : w 12 = v 12)
    (total : readLE a 4 (v 12+460) = i+j) (count : readLE a 4 (v 12+464) = j) :
    let t := depth rv w (i+j) j
    Frame domain v pc t a ∧ t 12 = v 12 ∧ t 11 = w 11 ∧ t 18 = w 18 ∧
      Link.AtPC text domain s (fuel+5) (if 31 < i then start+530 else start+233) t a := by
  let t := depth rv w (i+j) j
  have frame (op : Alu) : Frame domain v pc (depth op w (i+j) j) a := by
    unfold depth
    iterate 4 refine Frame.write ?_ _ _ (by decide)
    exact live
  have next : Link.AtPC text domain s (fuel+5)
      (if 31 < i then start+530 else start+233) t a := by
    have := stack.room
    apply hit.then_segment r.exit_.image (by decide)
    rw [r.prefix_.depth, rd,
      show rv.plus (v 12) 460 = v 12+460 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12) 464 = v 12+464 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (stack.field (by decide)) total ?_
    refine Link.Reaches.load (stack.field (by decide)) count ?_
    dsimp only
    have projected (op : Alu) (n j : Nat) :
        depth op w n j 10 = op.subWord (op.signed 32 n) (op.signed 32 j) ∧
        depth op w n j 14 = op.plus 0 31 := ⟨rfl,rfl⟩
    rw [(projected rv _ _).2, (projected rv _ _).1, depthEq branches limited,
      show rv.plus 0 31 = 31 by rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  exact ⟨frame rv, rd, rfl, rfl, next⟩

theorem Reader.guard (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+228) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (branches : ifs fs ≤ 32) (limited : loops fs ≤ 4)
    (fits : len < 2^32) (fields : ScanStack v a fs)
    (input : OperandReader (v 12) p len a bs) (rd : w 12 = v 12)
    (mode : w 11 = v 11) (scanning : v 11 ≠ 0) :
    ScanReply text domain s v pc a (Conditional.scan len fs bs) := by
  obtain ⟨frame, reader, flag, _, next⟩ :=
    r.checkDepth hit live stack branches limited rd
      (fields.depth.trans (count_depth fs).symm) fields.loops
  by_cases full : 31 < ifs fs
  · rw [if_pos full] at next
    rw [Conditional.scan.eq_def, if_pos (by omega)]
    have fail := next.then_tail r.exit_.image (by decide) (r.prefix_.full rv _)
    exact r.reject fail (frame.write 10 _ (by decide)) rfl
  rw [if_neg full] at next
  have room : fs.length < 36 := by have := count_depth fs; omega
  exact r.readSelector h next frame stack apart room fits fields input
    reader (flag.trans mode) scanning (by omega)

theorem Reader.preflight (r : Reader text start byte compact)
    (headers : Headers text bytes addr start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (stack : Stack domain v) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (input : OperandReader (v 12) p len m (0x53::bs)) (scanning : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len 0x53 bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m) (fits : len < 2^32)
    (state : ScanState v m ⟨pos, len, fs⟩) (ok : Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = 0x53::bs)
    (grammar : Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical dir current) :
    ScanReply text domain s v pc m (grammar.step wire ⟨pos, len, fs⟩) ∧
      ∀ next, grammar.step wire ⟨pos, len, fs⟩ = .inr next → Valid wire.length next := by
  refine ⟨?_, fun _ eq => grammar.valid_next ok eq⟩
  rw [Conditional.step grammar dir current read wireAt input.remaining
    (input.pos.symm.trans state.cursor)]
  have pending : Pending d 0x53 := ⟨fun z => (pool z).elim, fun _ => by decide⟩
  obtain ⟨_, w, keep, frame, hit⟩ := headers.scan entry ram h input bound field pointer scanning
    pending (fun _ => ⟨rom.toRodata, rom.protectedTable⟩)
  rw [WalkBatch.offset, if_neg (not_or.mpr ⟨pool, by decide⟩),
    show handler 0x53 = 226 by decide] at hit
  have group := headers.dispatch.group rv w
  dsimp only at group
  have hdr : w 15 = rv.plus 0 83 := keep 15 (by decide) (by decide) (by decide) (by decide)
  rw [if_neg (fun ne => ne hdr)] at group
  have next := hit.then_tail r.exit_.image (by decide) group
  have fields : ScanStack v m fs := ⟨state.depth, state.loops, state.frames⟩
  have small : fs.length ≤ 36 := by
    have : ifs fs ≤ 32 := ok.2.2.1
    have : loops fs ≤ 4 := ok.2.2.2
    have := count_depth fs
    omega
  apply ScanReply.before (ScanChanges.consumed (b := 0x53) (bs := bs) h)
  exact r.guard h next (frame.write 10 _ (by decide)) stack apart ok.2.2.1 ok.2.2.2 fits
    (scanStack fields small apart h.consumedOutside) (h.afterHeader input)
    (keep 12 (by decide) (by decide) (by decide) (by decide))
    (keep 11 (by decide) (by decide) (by decide) (by decide)) scanning

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
