import WalkExtendedRoute

/-! Classify the four direct encodings and the two family-b selectors.
The selector byte has already been consumed at the second call site. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

theorem Shared.select (r : Shared text start ext byte take)
    (route : Route (loadLinked text 0) ext)
    (hit : Link.AtPC text domain s fuel (start+141) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : w 11 = v 12) (selector : w 12 = kind.toNat) (dst : w 13 = k)
    (small : k < 2^64) (mode : w 8 = v 11)
    (op : extended kind ∨ kind = 0x30 ∨ kind = 0x32) :
    let u := callArgs w (v 11) start
    let c := ExtensionOp.saved u a
    ∃ n t, Selected domain v u t pc p len start c m bs ∧ t 9 = k ∧
      Link.AtPC text domain s n (ext+destination kind) t c := by
  let u := callArgs w (v 11) start
  let c := ExtensionOp.saved u a
  obtain ⟨cost, t, live, dest, tag, family, six, first⟩ :=
    r.enter route hit frame h input same rd selector dst small mode
  unfold destination
  by_cases join : hi kind = 6
  · rw [if_pos join] at first ⊢
    exact ⟨_, _, live, dest, first⟩
  rw [if_neg join] at first ⊢
  have test := route.stream rv t
  dsimp only at test
  rw [family, show put t 11 (rv.plus 0 1) 11 = 1 from rfl] at test
  have next := live.write 11 (rv.plus 0 1) rfl
  by_cases stream : hi kind = 1
  · rw [if_neg (fun ne => ne stream)] at test
    rw [if_pos stream]
    exact ⟨_, _, next, dest, first.then_tail r.exit_.image (by decide) test⟩
  rw [if_pos stream] at test
  rw [if_neg stream]
  let y := put t 11 (rv.plus 0 1)
  have second := first.then_tail r.exit_.image (by decide) test
  have compare := route.test rv y
  dsimp only at compare
  let z := put (put y 11 (rv.plus 0 94)) 10 (rv.plus 0 0)
  have remaining : Selected domain v u z pc p len start c m bs :=
    (next.write 11 _ rfl).write 10 _ rfl
  rw [show y 12 = kind.toNat from tag, show put (put y 11 (rv.plus 0 94)) 10 (rv.plus 0 0) 11 = 94 from rfl] at compare
  have finalKinds : kind = 0x5f ∨ kind = 0xcf ∨ kind = 0x30 ∨ kind = 0x32 := by
    unfold extended at op
    grind
  rcases finalKinds with rfl | rfl | rfl | rfl
  · rw [if_pos (by decide)] at compare
    have check := route.path rv z
    dsimp only at check
    rw [show put z 11 (rv.plus 0 207) 11 = 207 from rfl] at check
    rw [show z 12 = (0x5f : UInt8).toNat from tag, if_neg (by decide)] at check
    let d := put z 11 (rv.plus 0 207)
    have trim := route.trim rv d
    dsimp only at trim
    rw [show put d 11 (rv.plus 0 95) 11 = 95 from rfl] at trim
    rw [show d 12 = (0x5f : UInt8).toNat from tag, if_neg (by decide)] at trim
    have third := second.then_tail r.exit_.image (by decide) compare
    have fourth := third.then_tail r.exit_.image (by decide) check
    exact ⟨_, _, (remaining.write 11 _ rfl).write 11 _ rfl, dest,
      fourth.then_tail r.exit_.image (by decide) trim⟩
  · rw [if_pos (by decide)] at compare
    have check := route.path rv z
    dsimp only at check
    rw [show put z 11 (rv.plus 0 207) 11 = 207 from rfl] at check
    rw [show z 12 = (0xcf : UInt8).toNat from tag, if_pos (by decide)] at check
    have third := second.then_tail r.exit_.image (by decide) compare
    exact ⟨_, _, remaining.write 11 _ rfl, dest, third.then_tail r.exit_.image (by decide) check⟩
  · rw [if_neg (by decide)] at compare
    have check := route.tx rv z
    dsimp only at check
    rw [show put z 11 (rv.plus 0 48) 11 = 48 from rfl] at check
    rw [show z 12 = (0x30 : UInt8).toNat from tag, if_pos (by decide)] at check
    have third := second.then_tail r.exit_.image (by decide) compare
    exact ⟨_, _, remaining.write 11 _ rfl, dest, third.then_tail r.exit_.image (by decide) check⟩
  · rw [if_neg (by decide)] at compare
    have check := route.tx rv z
    dsimp only at check
    rw [show put z 11 (rv.plus 0 48) 11 = 48 from rfl] at check
    rw [show z 12 = (0x32 : UInt8).toNat from tag, if_neg (by decide)] at check
    let d := put z 11 (rv.plus 0 48)
    have tap := route.tap rv d
    dsimp only at tap
    rw [show put d 11 (rv.plus 0 50) 11 = 50 from rfl] at tap
    rw [show d 12 = (0x32 : UInt8).toNat from tag, if_neg (by decide)] at tap
    have third := second.then_tail r.exit_.image (by decide) compare
    have fourth := third.then_tail r.exit_.image (by decide) check
    exact ⟨_, _, (remaining.write 11 _ rfl).write 11 _ rfl, dest,
      fourth.then_tail r.exit_.image (by decide) tap⟩

theorem Shared.dispatch (r : Shared text start ext byte take)
    (route : Route (loadLinked text 0) ext)
    (hit : Link.AtPC text domain s fuel (start+141) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : w 11 = v 12) (selector : w 12 = kind.toNat) (dst : w 13 = k)
    (small : k < 2^64) (mode : w 8 = v 11) (scan : v 11 ≠ 0)
    (op : extended kind ∨ kind = 0x30 ∨ kind = 0x32) :
    ∃ n u t c, Scan domain v u t pc p len start c m bs ∧ t 9 = k ∧
      Link.AtPC text domain s n (ext+destination kind) t c := by
  obtain ⟨n, t, live, dest, next⟩ :=
    r.select route hit frame h input same rd selector dst small mode op
  exact ⟨n, _, t, _, ⟨live.toLive, live.reader, live.mode ▸ scan⟩, dest, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
