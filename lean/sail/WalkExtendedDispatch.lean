import WalkExtendedRoute

/-! Classify direct encodings, TAPBRANCH and the TXGET row.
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
    (hit : Link.AtPC text domain s fuel (start+151) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : w 11 = v 12) (selector : w 12 = kind.toNat) (dst : w 13 = k)
    (small : k < 2^64) (mode : w 8 = v 11)
    (op : extended kind ∨ hi kind = 4 ∨ kind = 0x32) :
    let u := callArgs w (v 11) start
    let c := ExtensionOp.saved u a
    ∃ n t, Selected domain v u t pc p len start c m bs ∧ t 9 = k ∧ t 12 = kind.toNat ∧
      Link.AtPC text domain s n (ext+destination kind) t c := by
  let u := callArgs w (v 11) start
  let c := ExtensionOp.saved u a
  obtain ⟨cost, t, live, dest, tag, family, six, first⟩ :=
    r.enter route hit frame h input same rd selector dst small mode
  unfold destination
  by_cases join : hi kind = 6
  · rw [if_pos join] at first ⊢
    exact ⟨_, _, live, dest, tag, first⟩
  rw [if_neg join] at first ⊢
  have field := route.tx rv t
  dsimp only at field
  rw [family, show put t 11 (rv.plus 0 4) 11 = 4 from rfl] at field
  let x := put t 11 (rv.plus 0 4)
  have next := live.write 11 (rv.plus 0 4) rfl
  by_cases tx : hi kind = 4
  · have ne : kind ≠ 0xcf := by rintro rfl; contradiction
    have nt : kind ≠ 0x5f := by rintro rfl; contradiction
    rw [if_pos tx] at field
    rw [if_neg (show hi kind ≠ 1 by omega), if_neg ne, if_neg nt, if_pos tx]
    exact ⟨_, _, next, dest, tag, first.then_tail r.exit_.image (by decide) field⟩
  rw [if_neg tx] at field
  have second := first.then_tail r.exit_.image (by decide) field
  have test := route.stream rv x
  dsimp only at test
  rw [show x 10 = hi kind from family, show put x 11 (rv.plus 0 1) 11 = 1 from rfl] at test
  have remaining := next.write 11 (rv.plus 0 1) rfl
  by_cases stream : hi kind = 1
  · rw [if_neg (fun ne => ne stream)] at test
    rw [if_pos stream]
    exact ⟨_, _, remaining, dest, tag, second.then_tail r.exit_.image (by decide) test⟩
  rw [if_pos stream] at test
  rw [if_neg stream]
  let y := put x 11 (rv.plus 0 1)
  have third := second.then_tail r.exit_.image (by decide) test
  have compare := route.tap rv y
  dsimp only at compare
  rw [show y 12 = kind.toNat from tag, show put y 10 (rv.plus 0 50) 10 = 50 from rfl] at compare
  by_cases tap : kind = 0x32
  · subst kind
    rw [if_pos (by decide)] at compare
    exact ⟨_, _, remaining.write 10 _ rfl, dest, tag, third.then_tail r.exit_.image (by decide) compare⟩
  rw [if_neg (show kind.toNat ≠ 50 from fun eq => tap (UInt8.toNat_inj.mp eq))] at compare
  let z := put y 10 (rv.plus 0 50)
  have fourth := third.then_tail r.exit_.image (by decide) compare
  have check := route.path rv z
  dsimp only at check
  rw [show z 12 = kind.toNat from tag, show put z 10 (rv.plus 0 207) 10 = 207 from rfl] at check
  have last : kind = 0xcf ∨ kind = 0x5f := by unfold extended at op; grind
  rcases last with rfl | rfl
  · rw [if_pos (by decide)] at check
    exact ⟨_, _, (remaining.write 10 _ rfl).write 10 _ rfl, dest, tag,
      fourth.then_tail r.exit_.image (by decide) check⟩
  rw [if_neg (by decide)] at check
  let d := put z 10 (rv.plus 0 207)
  have trim := route.trim rv d
  dsimp only at trim
  rw [show d 12 = (0x5f : UInt8).toNat from tag,
      show put d 10 (rv.plus 0 95) 10 = 95 from rfl, if_neg (by decide)] at trim
  have fifth := fourth.then_tail r.exit_.image (by decide) check
  exact ⟨_, _, ((remaining.write 10 _ rfl).write 10 _ rfl).write 10 _ rfl, dest, tag,
    fifth.then_tail r.exit_.image (by decide) trim⟩

theorem Shared.dispatch (r : Shared text start ext byte take)
    (route : Route (loadLinked text 0) ext)
    (hit : Link.AtPC text domain s fuel (start+151) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a bs) (same : Outside v a m)
    (rd : w 11 = v 12) (selector : w 12 = kind.toNat) (dst : w 13 = k)
    (small : k < 2^64) (mode : w 8 = v 11) (scan : v 11 ≠ 0)
    (op : extended kind ∨ hi kind = 4 ∨ kind = 0x32) :
    ∃ n u t c, Scan domain v u t pc p len start c m bs ∧ t 9 = k ∧ t 12 = kind.toNat ∧
      Link.AtPC text domain s n (ext+destination kind) t c := by
  obtain ⟨n, t, live, dest, tag, next⟩ :=
    r.select route hit frame h input same rd selector dst small mode op
  exact ⟨n, _, t, _, ⟨live.toLive, live.reader, live.mode ▸ scan⟩, dest, tag, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
