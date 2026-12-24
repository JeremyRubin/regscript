import ZstdDecode
import ZstdPrefix

/-! Establish the prefix reader's actual ABI and memory from the two
  nested decode frames. The body may be malformed or empty. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def inner (v : Registers) := stack v-256

structure DirectEntry (domain : Nat → Prop) (v : Registers) : Prop extends Entry domain v where
  room : 256 ≤ stack v
  localStack : Mapped domain 256 (inner v)
  work : v 10 ≠ 0
  output : v 13 ≠ 0
  size : v 14 ≠ 0
  small : v 14 ≤ 131072

structure Source (domain : Nat → Prop) (v : Registers) (m : RAM) (body : List Byte) : Prop where
  length : v 12 = body.length
  fits : v 11+body.length < 2^64
  mapped : Mapped domain body.length (v 11)
  away : v 2 ≤ v 11 ∨ v 11+body.length ≤ inner v
  bytes : ∀ i b, body[i]? = some b → (m (v 11 + i)).toNat = b.toNat

def setup (v w : Registers) (m : RAM) :=
  let saved := applyStores (Spill.saves w (inner v) decodeSlots) (direct v m)
  storeLE (storeLE saved 8 (inner v+136) (v 11)) 8 (inner v+144) (v 12)

def parsed (v w : Registers) (m : RAM) (body : List Byte) :=
  applyStores (RVPrefix.events body (inner v+136) (stack v+24) (v 11)) (setup v w m)

structure LocalRegs (v w t : Registers) : Prop where
  sp : t 2 = inner v
  out : t 8 = stack v+8
  tape : t 9 = stack v+24
  work : t 18 = v 10
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ decodeSlots.map Prod.fst → t i = w i

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w v t u : Registers} {start decoder reader fuel : Nat} {body : List Byte}

theorem LocalRegs.keep (h : LocalRegs v w t) (same : Preserved t u) : LocalRegs v w u :=
  ⟨(same 2 rfl).trans h.sp, (same 8 rfl).trans h.out, (same 9 rfl).trans h.tape,
   (same 18 rfl).trans h.work, fun i q ne free => (same i q).trans (h.fixed i q ne free)⟩

theorem DirectEntry.innerTop (h : DirectEntry domain v) : inner v+256 = stack v :=
  Nat.sub_add_cancel h.room

theorem decodeInside : ∀ x ∈ decodeSlots, x.2+8 ≤ 256 := by decide

theorem setup.keep (h : DirectEntry domain v) {k : Nat}
    (away : k < inner v ∨ stack v ≤ k) : setup v w m k = direct v m k := by
  have := h.innerTop
  rw [setup, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  apply Spill.untouched_byte
  intro x mem
  have := decodeInside x mem
  omega

theorem DecodeCode.prefixCall (code : DecodeCode (loadLinked text 0) decoder reader)
    (image : Link.Image text) (h : DirectEntry domain v) (args : Arguments v w start)
    (hit : Link.AtPC text domain s fuel decoder w (direct v m)) :
    ∃ t, LocalRegs v w t ∧ t 1 = address (decoder+28) ∧ t 10 = inner v+136 ∧
      t 11 = stack v+24 ∧ Link.AtPC text domain s (fuel+28) reader t (setup v w m) := by
  have := h.top
  have := h.innerTop
  have := h.fits 2
  have := h.small
  have move : rv.plus (stack v) (2^64-256) = inner v := by
    change (stack v+(2^64-256)) % 2^64 = _
    omega
  have enter : Link.AtPC text domain s (fuel+17) (decoder+17) (put w 2 (inner v))
      (setup v w m) := by
    apply hit.then_segment image (k := 17) (by decide)
    rw [code.enter, args.sp, move, args.body, args.len, args.work]
    dsimp only
    rw [if_neg h.work,
      show rv.plus (inner v) 136 = inner v+136 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (inner v) 144 = inner v+144 from Nat.mod_eq_of_lt (by omega)]
    apply Link.Reaches.save (size := 256) (by omega) decodeInside
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))
  obtain ⟨base, _, size, _⟩ := direct.words (m := m) h.toEntry h.small
  let a := put (put (put w 2 (inner v)) 8 (stack v+8)) 11 (v 13)
  have output : Link.AtPC text domain s (fuel+20) (decoder+20) a (setup v w m) := by
    apply enter.then_segment image (k := 3) (by decide)
    rw [code.output, show put w 2 (inner v) 13 = stack v+8 from args.out,
      show rv.plus (stack v+8) 0 = stack v+8 from Nat.mod_eq_of_lt (by omega)]
    have load : readLE (setup v w m) 8 (stack v+8) = v 13 :=
      (read_same _ _ (fun _ lo hi => setup.keep h (.inr (by omega)))).trans base
    refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega)) load ?_
    dsimp only
    rw [if_neg h.output]
    exact Link.Reaches.tail _ _ _ _
  let b := put a 11 (v 14)
  have width : Link.AtPC text domain s (fuel+22) (decoder+22) b (setup v w m) := by
    apply output.then_segment image (k := 2) (by decide)
    rw [code.size, show a 8 = stack v+8 from rfl,
      show rv.plus (stack v+8) 12 = stack v+20 from Nat.mod_eq_of_lt (by omega)]
    have load : readLE (setup v w m) 4 (stack v+20) = v 14 :=
      (read_same _ _ (fun _ lo hi => setup.keep h (.inr (by omega)))).trans size
    refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega)) load ?_
    dsimp only
    rw [show rv.signed 32 (v 14) = v 14 from if_pos (by omega), if_neg h.size]
    exact Link.Reaches.tail _ _ _ _
  let t := put (prefixRegs rv b) 1 (address (decoder+28))
  have next := width.then_tail image (by decide) (code.prepare _ _)
  have tape : rv.plus (stack v+8) 16 = stack v+24 := Nat.mod_eq_of_lt (by omega)
  refine ⟨t, ⟨rfl, rfl, tape, ?_, ?_⟩, rfl, Nat.mod_eq_of_lt (show inner v+136 < 2^64 by omega), ?_,
    next.then_tail image (by decide) (Replay.direct_call code.call _)⟩
  · change rv.plus (w 10) 0 = _
    rw [args.work]
    exact Nat.mod_eq_of_lt (h.fits 10)
  · intro i q ne free
    have other : i ≠ 1 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 18 := by
      simp [decodeSlots] at free; simp [volatile] at q; omega
    simp only [t, prefixRegs, b, a, put, other, ne, ↓reduceIte]
  change rv.plus (rv.plus (stack v+8) 16) 0 = _
  rw [tape]
  exact Nat.mod_eq_of_lt (by omega)

theorem DecodeCode.parse (code : DecodeCode (loadLinked text 0) decoder reader)
    (leaf : Link.Leaf text reader readPrefixBytes)
    (h : DirectEntry domain v) (source : Source domain v m body) (args : Arguments v w start)
    (hit : Link.AtPC text domain s fuel decoder w (direct v m)) :
    let a := parsed v w m body
    (∀ i, (i < inner v+136 ∨ inner v+152 ≤ i) → (i < stack v+24 ∨ stack v+32 ≤ i) →
      a i = setup v w m i) ∧
      ∃ t, LocalRegs v w t ∧ t 10 = prefixResult (v 11) body ∧
        Link.AtPC text domain s (fuel+109) (decoder+28) t a := by
  have := h.top
  have := h.innerTop
  have := h.fits 2
  have := source.away
  obtain ⟨t, regs, link, p, out, call⟩ := code.prefixCall leaf.toImage h args hit
  have base : readLE (setup v w m) 8 (inner v+136) = v 11 := by
    unfold setup
    dsimp only
    rw [read_same (other := storeLE (applyStores (Spill.saves w (inner v) decodeSlots)
      (direct v m)) 8 (inner v+136) (v 11)) _ _
      (fun i lo hi => store_outside _ _ _ _ _ (by omega))]
    exact read_store _ _ _ _ (h.fits 11)
  have len : readLE (setup v w m) 8 (inner v+136+8) = body.length :=
    (read_store _ _ _ _ (h.fits 12)).trans source.length
  have backing : ∀ i b, body[i]? = some b → (setup v w m (v 11 + i)).toNat = b.toNat := by
    intro i b mem
    have := (List.getElem?_eq_some_iff.mp mem).choose
    rw [setup.keep h (by omega), direct.keep (by omega) h.space, source.bytes i b mem]
  obtain ⟨keep, u, same, result, back⟩ := runPrefix leaf call link p out
    (by omega) (by omega) source.fits (by omega) (by omega) (by omega)
    (fun i lo hi => h.localStack i (by omega) (by omega)) source.mapped base len backing
  exact ⟨keep, u, regs.keep same, result, back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
