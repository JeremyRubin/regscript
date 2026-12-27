import ExecJoinCopy

/-! Induct over the remaining descriptors while preserving the
  already copied prefix. A zero length skips the pointer load, and
  a zero count reaches the writer without touching the table. -/
namespace RegScript.RV64.SailProof.BaseOp.Join

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM}
  {text : List Nat} {pc start writer fuel i n total : Nat} {work : Work}
  {x pre : Bytes} {xs : List Bytes}

private theorem readSpan (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+357) w m)
    (loop : Loop domain v w pc m i total pre.length)
    (mapped : Mapped domain 1648 (base v)) (bound : i < 64)
    (items : Items domain v m i (x::xs)) (count : readLE m 8 (base v+1568) = n)
    (num : w 10 = n) (prior : SourceOp.Borrow domain m (base v+16) pre)
    (fits : pre.length+x.length ≤ 520) :
    Link.ThroughMemory text domain (Copied text domain v pc start m i n total pre x) s := by
  obtain ⟨_, length, body, _⟩ := items
  have := loop.stack.top
  have := loop.stack.fits 2
  have next : Link.AtPC text domain s (fuel+2)
      (if x.length ≠ 0 then start+347 else start+359) (put w 12 x.length) m := by
    apply hit.then_segment image (by decide)
    rw [code.length, loop.cursor, show rv.plus (base v+544+16 * i) 0 = base v+544+16 * i from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) length ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have held := loop.set 12 x.length (by decide)
  by_cases nonempty : x.length ≠ 0
  · rw [if_pos nonempty] at next
    obtain ⟨p, ptr, src, away, _⟩ := body nonempty
    exact code.copySpan image next held mapped bound rfl length count ptr prior src away fits
  rw [if_neg nonempty] at next
  have zero : x.length = 0 := by omega
  have skip := next.then_tail image (by decide) (code.skip rv _)
  exact .done ⟨_, _, _, held.set 11 _ (by decide), num, zero.symm, fun _ _ => rfl,
    by simpa [List.length_eq_zero_iff.mp zero] using prior, skip⟩

private theorem increment {off len : Nat} (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+353) w m)
    (loop : Loop domain v w pc m i total off) (bound : i < 64)
    (num : w 10 = n) (size : w 11 = len) (fits : off+len ≤ 520) :
    ∃ u, Loop domain v u pc m (i+1) total (off+len) ∧ u 10 = n ∧
      Link.AtPC text domain s (fuel+4)
        (if i+1 ≥ n then start+361 else start+357) u m := by
  let t := advance rv w
  have := loop.stack.top
  have := loop.stack.fits 2
  have idx : t 19 = i+1 := by
    change rv.plus (w 19) 1 = _
    rw [loop.index]; exact Nat.mod_eq_of_lt (by omega)
  have ptr : t 21 = base v+544+16 * (i+1) := by
    change rv.plus (w 21) 16 = _
    rw [loop.cursor]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
  have pos : t 20 = off+len := by
    change rv.plus (w 11) (w 20) = _
    rw [size, loop.offset]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
  have held : Live domain v t pc m := by
    unfold t advance
    iterate 3 refine Live.set ?_ _ _ (by decide)
    exact loop.toLive
  refine ⟨t, ⟨held, loop.size, idx, pos, ptr, loop.output⟩, num, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.next]
  dsimp only
  rw [show advance rv w 19 = i+1 from idx, show advance rv w 10 = n from num]
  split <;> exact Link.Reaches.tail _ _ _ _

def Done (text : List Nat) (domain : Nat → Prop) (v : Registers)
    (pc start : Nat) (m : RAM) (out : Bytes) (back : Cpu) :=
  ∃ t a k, Live domain v t pc a ∧ t 18 = out.length ∧ Outside v a m ∧
    SourceOp.Borrow domain a (base v+16) out ∧ Link.AtPC text domain back k (start+361) t a

private theorem copyLoop (code : Code (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if i ≥ n then start+361 else start+357) w m)
    (loop : Loop domain v w pc m i total pre.length)
    (mapped : Mapped domain 1648 (base v)) (above : v 2 ≤ v 10) (bound : n ≤ 64)
    (items : Items domain v m i xs) (count : readLE m 8 (base v+1568) = n)
    (num : w 10 = n) (prior : SourceOp.Borrow domain m (base v+16) pre)
    (remaining : i+xs.length = n) (size : pre.length+xs.flatten.length = total)
    (fits : total ≤ 520) :
    Link.ThroughMemory text domain (Done text domain v pc start m (pre++xs.flatten)) s := by
  induction xs generalizing s w m fuel i pre with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at remaining
    rw [if_pos (show i ≥ n by omega)] at hit
    simp only [List.flatten_nil, List.append_nil]
    simp only [List.flatten_nil, List.length_nil, Nat.add_zero] at size
    exact .done ⟨_, m, _, loop.toLive, loop.size.trans size.symm, fun _ _ => rfl, prior, hit⟩
  | cons x xs ih =>
    rw [List.length_cons] at remaining
    rw [List.flatten_cons, List.length_append] at size
    rw [if_neg (show ¬i ≥ n by omega)] at hit
    rw [List.flatten_cons, ← List.append_assoc]
    refine (readSpan code image hit loop mapped (by omega) items count num prior (by omega)).bind ?_
    intro back copied
    obtain ⟨t, a, _, frame, ct, len, keep, val, next⟩ := copied
    obtain ⟨u, step, ct', go⟩ := increment code image next frame (by omega) ct len (by omega)
    rw [← List.length_append] at step
    have tail : Items domain v a (i+1) xs :=
      (show Items domain v m (i+1) xs from items.2.2.2).keep loop.stack.top above
        (by omega) (fun k outside _ => keep k outside)
    have liveCount : readLE a 8 (base v+1568) = n :=
      (read_same _ _ (fun k lo hi => keep k (by omega))).trans count
    refine (ih go step tail liveCount ct' val (by omega) (by rw [List.length_append]; omega)).map ?_
    rintro endAt ⟨r, z, k, held, total', same, out, finish⟩
    exact ⟨r, z, k, held, total', fun j away => (same j away).trans (keep j away), out, finish⟩

theorem Code.copyAll (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+341) w m)
    (live : Live domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (above : v 2 ≤ v 10) (parts : Parts domain v m xs) (count : w 10 = xs.length)
    (size : w 18 = xs.flatten.length) (fits : xs.flatten.length ≤ 520) :
    Link.ThroughMemory text domain (Done text domain v pc start m xs.flatten) s := by
  have := live.stack.top
  have := live.stack.fits 2
  have prior : SourceOp.Borrow domain m (base v+16) [] :=
    ⟨by simp; omega, by intro k lo hi; simp at hi; omega, by simp⟩
  have test := code.test w
  rw [count] at test
  by_cases empty : xs.length = 0
  · rw [if_pos empty] at test
    exact .done ⟨_, m, _, live, size, fun _ _ => rfl,
      by simpa [List.length_eq_zero_iff.mp empty] using prior, hit.then_tail image (by decide) test⟩
  rw [if_neg empty] at test
  have go := (hit.then_tail image (by decide) test).then_tail image (by decide) (code.beginCopy rv _)
  let t := setup rv w
  have held : Live domain v t pc m := by
    unfold t setup
    iterate 4 refine Live.set ?_ _ _ (by decide)
    exact live
  have loop : Loop domain v t pc m 0 xs.flatten.length 0 := by
    refine ⟨held, size, rfl, rfl, ?_, ?_⟩
    · change rv.plus (w 2) 544 = _
      rw [live.sp]; exact Nat.mod_eq_of_lt (by omega)
    change rv.plus (w 2) 16 = _
    rw [live.sp]; exact Nat.mod_eq_of_lt (by omega)
  have atLoop : Link.AtPC text domain s (fuel+1+5)
      (if 0 ≥ xs.length then start+361 else start+357) t m := by
    rw [if_neg (by omega)]; exact go
  exact copyLoop (pre := []) code image atLoop loop mapped above parts.bound parts.items parts.count
    count prior (by simp) (by simp) fits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Join
