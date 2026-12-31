import ExecWriteUintStart

/-! After storing byte k the loop shifts the remaining value by
  eight. The register tested for overflow still holds the value
  from immediately before the final shift. -/
namespace RegScript.RV64.SailProof.Uint

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s back : Cpu} {v w u : Registers} {m a r : RAM}
  {text : List Nat} {pc site writer fuel n width k : Nat} {xs : List UInt8} {ok : Bool}

private theorem counter (i : Nat) (count : i+k+1 = width) (bound : width ≤ 8) :
    rv.addWord (rv.subWord 0 width) (rv.plus i 1) = 0 ↔ k = 0 := by
  simp only [rv, subw, addw, add, sx]
  split <;> split <;> omega

private theorem advanceIndex (i : Nat) (count : i+k+1 = width) (bound : width ≤ 8)
    (live : k ≠ 0) :
    rv.plus k (2^64-1) = k-1 ∧ rv.plus i 1+(k-1)+1 = width := by
  simp only [rv, add]
  omega

private theorem progress (op : Alu) (w : Registers) :
    let u := next op (backwards op w)
    u 17 = op.plus (w 17) (2^64-1) ∧ u 15 = op.plus (w 15) 1 ∧
    u 7 = op.addWord (w 16) (op.plus (w 15) 1) := ⟨rfl, rfl, rfl⟩

private theorem state (op : Alu) (cur : Cursor domain v w pc m width)
    (same : ∀ i, v 2-16+8 ≤ i → i < v 2 → a i = m i) :
    let t := next op (backwards op w)
    Cursor domain v t pc a width ∧ t 12 = op.right (op.plus (w 12) 0) 8 ∧
      t 6 = op.plus (w 12) 0 := by
  have regs : Preserved w (next op (backwards op w)) := by
    unfold next backwards choose
    iterate 9 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  exact ⟨⟨cur.toFrame.keep regs same, cur.arg, cur.dst, cur.size, cur.big, cur.buf, cur.neg⟩,
    rfl, rfl⟩

private theorem address_eq {base : Nat} (top : base+16 < 2^64) (small : k < 8) :
    rv.plus (rv.plus base (rv.right (rv.left k 32) 32)) 0 = base+k := by
  simp only [rv, slli, add, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem branch {addr x : Nat} (stop : u 7 = 0 ↔ k = 0) :
    Link.Reaches domain
      (.write 1 addr x (if u 7 = 0 then .tail (address (site+26)) u
        else .tail (address (site+21)) u)) m
      ⟨address (if k = 0 then site+26 else site+21), u, storeLE m 1 addr x⟩ := by
  refine Link.Reaches.store rfl ?_
  by_cases last : k = 0
  · rw [if_pos (stop.mpr last), if_pos last]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg (mt stop.mp last), if_neg last]
  exact Link.Reaches.tail _ _ _ _

private theorem storeDigit (code : Code (loadLinked text 0) site writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+12) w m)
    (stop : next rv w 7 = 0 ↔ k = 0) :
    Link.AtPC text domain s (fuel+9) (if k = 0 then site+26 else site+21) (next rv w)
      (storeLE m 1 (rv.plus (target rv w) 0) (rv.byte (w 6))) := by
  apply hit.then_segment image (by decide)
  rw [code.digit]
  exact branch stop

/-- Register a5 counts emitted bytes, while a7 indexes the next
big-endian store. The word-sized sum with the negated width controls
the loop exit even though a7 wraps after the final store. -/
private theorem digitStep (code : Code (loadLinked text 0) site writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+21) w m)
    (cur : Cursor domain v w pc m width)
    (dst : w 17 = k ∧ w 15+k+1 = width) (bound : width ≤ 8) (word : w 12 < 2^64) :
    let a := storeLE m 1 (v 2-16+k) (w 12%256)
    ∃ u, Cursor domain v u pc a width ∧ u 12 = w 12 >>> 8 ∧ u 6 = w 12 ∧
      (k ≠ 0 → u 17 = k-1 ∧ u 15+(k-1)+1 = width) ∧ Link.AtPC text domain s (fuel+3+2+9)
        (if k = 0 then site+26 else site+21) u a := by
  have top := cur.valid 2
  have room := cur.room
  have select := code.select rv w
  rw [cur.big, if_neg (by simp)] at select
  let p := backwards rv w
  have atDigit : Link.AtPC text domain s (fuel+3+2) (site+12) p m :=
    (hit.then_tail image (by decide) select).then_tail image (by decide) (code.big rv _)
  have same : p 6 = w 12 := Nat.mod_eq_of_lt word
  have index : p 12 = k := by
    change rv.plus (w 17) 0 = k
    rw [dst.1]
    exact Nat.mod_eq_of_lt (by omega)
  have pos : rv.plus (target rv p) 0 = v 2-16+k := by
    rw [target, index, show p 5 = v 2-16 from cur.buf]
    exact address_eq (by omega) (by omega)
  have advance : k ≠ 0 →
      next rv p 17 = k-1 ∧ next rv p 15+(k-1)+1 = width := by
    rw [(progress rv w).1, (progress rv w).2.1, dst.1]
    exact advanceIndex _ dst.2 bound
  have stop : next rv p 7 = 0 ↔ k = 0 := by
    rw [(progress rv w).2.2, cur.neg]
    exact counter _ dst.2 bound
  have step := storeDigit code image atDigit stop
  rw [pos, same] at step
  obtain ⟨frame, value, high⟩ := state rv cur
    (a := storeLE m 1 (v 2-16+k) (w 12%256))
    (fun i lo hi => store_outside _ _ _ _ _ (by omega))
  have original : rv.plus (w 12) 0 = w 12 := Nat.mod_eq_of_lt word
  rw [original] at value high
  exact ⟨_, frame, value, high, advance, step⟩

private theorem digits (code : Code (loadLinked text 0) site writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+21) w m)
    (cur : Cursor domain v w pc m width)
    (dst : w 17 = k ∧ w 15+k+1 = width) (small : k < width) (bound : width ≤ 8)
    (value : w 12 = n >>> (8*(width-1-k))) (valid : n < 2^64) :
    ∃ f u a, Cursor domain v u pc a width ∧ u 6 = n >>> (8*(width-1)) ∧
      (∀ i, i < v 2-16 ∨ v 2-16+k < i → a i = m i) ∧
      (∀ j, j ≤ k → readLE a 1 (v 2-16+j) = (n >>> (8*(width-1-j)))%256) ∧
      Link.AtPC text domain s f (site+26) u a := by
  induction k generalizing fuel w m with
  | zero =>
    have word : w 12 < 2^64 := by rw [value]; exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) valid
    obtain ⟨u, live, _, high, _, step⟩ := digitStep code image hit cur dst bound word
    refine ⟨_, u, _, live, high.trans value, fun i away => store_outside _ _ _ _ _ (by omega),
      ?_, step⟩
    intro j le
    have eq : j = 0 := by omega
    subst j
    rw [← value]
    exact read_store _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 256))
  | succ k ih =>
    have word : w 12 < 2^64 := by rw [value]; exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) valid
    obtain ⟨u, live, rest, _, advance, step⟩ := digitStep code image hit cur dst bound word
    rw [if_neg (by omega)] at step
    have shifted : u 12 = n >>> (8*(width-1-k)) := by
      rw [rest, value, ← Nat.shiftRight_add, show 8*(width-1-(k+1))+8 = 8*(width-1-k) by omega]
    obtain ⟨_, t, a, held, high, same, bytes, done⟩ :=
      ih step live (advance (by omega)) (by omega) shifted
    refine ⟨_, t, a, held, high, fun i away =>
      (same i (by omega)).trans (store_outside _ _ _ _ _ (by omega)), ?_, done⟩
    intro j le
    by_cases last : j = k+1
    · subst j
      rw [← value]
      exact (read_same _ _ (fun i lo hi => same i (by omega))).trans
        (read_store _ _ _ _ (Nat.mod_lt _ (by decide : 0 < 256)))
    exact bytes j (by omega)

theorem Code.loop (code : Code (loadLinked text 0) site writer) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+21) w m)
    (cur : Cursor domain v w pc m width)
    (value : w 12 = n) (dst : w 17 = width-1 ∧ w 15 = 0)
    (positive : 1 ≤ width) (bound : width ≤ 8) (valid : n < 2^64) :
    ∃ f u a, Cursor domain v u pc a width ∧ u 6 = n >>> (8*(width-1)) ∧
      (∀ i, i < v 2-16 ∨ v 2 ≤ i → a i = m i) ∧
      SourceOp.Borrow domain a (v 2-16) (VM.bigEndian n width) ∧
      Link.AtPC text domain s f (site+26) u a := by
  have := cur.room
  have := cur.valid 2
  obtain ⟨_, t, a, held, high, same, bytes, done⟩ :=
    digits (k := width-1) code image hit cur ⟨dst.1, by omega⟩ (by omega) bound (by simpa using value) valid
  have size : (VM.bigEndian n width).length = width := by simp [VM.bigEndian]
  refine ⟨_, t, a, held, high, fun i away => same i (by omega), ⟨by omega,
    fun i lo hi => cur.mapped i lo (by omega), ?_⟩, done⟩
  intro j b found
  have before := (List.getElem?_eq_some_iff.mp found).choose
  rw [size] at before
  rw [VM.bigEndian, List.getElem?_map, List.getElem?_eq_getElem (by simp; exact before),
    List.getElem_reverse, List.getElem_range] at found
  cases found
  rw [List.length_range]
  exact bytes j (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Uint
