import ExecJoinCopy
import ExecJoinMeasure
import ExecPolicyWriteWordBytes

/-! In FRAMED mode each resolved element contributes its own
little-endian length, including elements with no payload. The linked
code writes eight bytes before testing the payload length. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Join

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open PolicyOp.WriteWord (storeBytes)

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel i total : Nat} {tag : UInt8} {x pre : Bytes}

private theorem appended (stack : Stack domain v pc)
    (prior : SourceOp.Borrow domain m (base v+192) pre)
    (fits : pre.length+8 ≤ 520) (len : Nat) :
    SourceOp.Borrow domain (storeBytes m (base v+192+pre.length) len 8)
      (base v+192) (pre ++ ReleaseWords.word len) := by
  have := stack.top
  have := stack.fits 2
  have size : (ReleaseWords.word len).length = 8 := by simp [ReleaseWords.word]
  refine ⟨by rw [List.length_append, size]; omega, ?_, ?_⟩
  · rw [List.length_append, size]
    exact fun k lo hi => stack.mapped k (by omega) (by omega)
  intro j b found
  by_cases inside : j < pre.length
  · rw [List.getElem?_append_left inside] at found
    exact (prior.keep (fun k lo hi => storeBytes.keep (.inl hi))).bytes _ _ found
  rw [List.getElem?_append_right (by omega)] at found
  rw [show base v+192+j = base v+192+pre.length+(j-pre.length) by omega]
  exact (storeBytes.value (domain := domain) (by omega)
    (fun k lo hi => stack.mapped k (by omega) (by omega))).bytes _ _ found

private theorem emit (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+179) w m)
    (loop : Loop domain v w pc m tag i total pre.length) (bound : i < 64)
    (len : readLE m 8 (base v+1248+16 * i) = x.length) (fits : pre.length+8 ≤ 520) :
    let t := prefixArgs rv w x.length
    Link.AtPC text domain s (fuel+8+10) (start+197) (afterPrefix rv t)
      (storeBytes m (base v+192+pre.length) x.length 8) := by
  have := loop.stack.top
  have := loop.stack.fits 2
  intro t
  have load : Link.AtPC text domain s (fuel+8) (start+187) t m := by
    apply hit.then_segment image (by decide)
    rw [code.fields, loop.cursor, show rv.plus (base v+1248+16 * i) 0 = base v+1248+16 * i
      from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => loop.stack.mapped k (by omega) (by omega))
      len (.tail _ _ _ _)
  have dest : t 11 = base v+192+pre.length := by
    change rv.plus (w 24) (w 22) = _
    rw [loop.output, loop.offset]; exact Nat.mod_eq_of_lt (by omega)
  have offset (j : Nat) (small : j ≤ 7) : rv.plus (t 11) j = base v+192+pre.length+j := by
    rw [dest]; exact Nat.mod_eq_of_lt (by omega)
  apply load.then_segment image (by decide)
  rw [code.storePrefix, offset 0 (by decide), offset 1 (by decide), offset 2 (by decide),
    offset 3 (by decide), offset 4 (by decide), offset 5 (by decide), offset 6 (by decide),
    offset 7 (by decide)]
  iterate 8 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

theorem Code.readLength (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+208) w m)
    (loop : Loop domain v w pc m tag i total pre.length) (bound : i < 64)
    (len : readLE m 8 (base v+1248+16 * i) = x.length)
    (prior : SourceOp.Borrow domain m (base v+192) pre)
    (fits : pre.length+(header tag x).length ≤ 520) :
    ∃ u a n, Loop domain v u pc a tag i total (pre ++ header tag x).length ∧
      u 10 = w 10 ∧ u 12 = x.length ∧ Outside v a m ∧
      SourceOp.Borrow domain a (base v+192) (pre ++ header tag x) ∧
      Link.AtPC text domain s n (if x.length ≠ 0 then start+198 else start+211) u a := by
  have := loop.stack.top
  have := loop.stack.fits 2
  have test := code.framed rv w
  simp only [loop.mode, (flags tag).2] at test
  unfold header at fits ⊢
  by_cases framed : 128 ≤ tag.toNat
  · rw [if_pos framed] at test fits ⊢
    have size : (ReleaseWords.word x.length).length = 8 := by simp [ReleaseWords.word]
    rw [size] at fits
    have next := emit code image (hit.then_tail image (by decide) test) loop bound len fits
    let t := prefixArgs rv w x.length
    let u := afterPrefix rv t
    let a := storeBytes m (base v+192+pre.length) x.length 8
    have keep : Outside v a m := fun k outside => storeBytes.keep (by omega)
    have held : Live domain v u pc m tag := by
      unfold u afterPrefix t prefixArgs
      iterate 10 refine Live.set ?_ _ _ (by decide)
      exact loop.toLive
    have off : u 22 = (pre ++ ReleaseWords.word x.length).length := by
      change rv.plus (w 22) 8 = _
      rw [loop.offset, List.length_append, size]
      exact Nat.mod_eq_of_lt (by omega)
    have active : Loop domain v u pc a tag i total (pre ++ ReleaseWords.word x.length).length :=
      ⟨held.saved (.refl _) (fun k lo hi => keep k (by omega)), loop.size, loop.index, off,
        loop.cursor, loop.output⟩
    have check := code.empty u
    rw [show u 12 = x.length from rfl] at check
    refine ⟨u, a, fuel+1+8+10+1, active, rfl, rfl, keep, appended loop.stack prior fits _, ?_⟩
    by_cases zero : x.length = 0
    · rw [if_neg (by omega)]
      rw [if_pos zero] at check
      exact next.then_tail image (by decide) check
    rw [if_pos zero]
    rw [if_neg zero] at check
    exact next.then_tail image (by decide) check
  rw [if_neg framed] at test ⊢
  rw [List.append_nil]
  refine ⟨_, m, fuel+1+2, loop.set 12 x.length (by decide), rfl, rfl, fun _ _ => rfl, prior, ?_⟩
  apply (hit.then_tail image (by decide) test).then_segment (k := 2) image (by decide)
  rw [code.length, loop.cursor, show rv.plus (base v+1248+16 * i) 0 = base v+1248+16 * i from
    Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => loop.stack.mapped k (by omega) (by omega)) len ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Join
