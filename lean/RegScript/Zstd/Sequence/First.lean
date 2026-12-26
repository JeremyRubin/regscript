import RegScript.Zstd.Sequence.Header

/-! The first step of a nonempty sequence section has three initialized FSE rows.
    Offset, match and literal extra bits are read in that order. -/
namespace RegScript.Zstd.Sequence

structure FirstRequest (s : SeqStream) (l o d : Entry) (b c mb lb : Nat) : Prop where
  ll : s.tables.ll.entries[s.states.ll]? = some l
  off : s.tables.of.entries[s.states.of]? = some o
  ml : s.tables.ml.entries[s.states.ml]? = some d
  lit : l.symbol < 36
  offset : o.symbol < 32
  mat : d.symbol < 53
  mlBits : Wire.mlBits[d.symbol]? = some b
  llBits : Wire.llBits[l.symbol]? = some c
  mlBase : Wire.mlBase[d.symbol]? = some mb
  llBase : Wire.llBase[l.symbol]? = some lb
  widths : b ≤ 16 ∧ c ≤ 16
  bases : mb < 2^17 ∧ lb < 2^17

private theorem lookup (xs : List Nat) {i bound : Nat} (valid : i < xs.length)
    (small : xs.all (· < bound) = true) : ∃ x, xs[i]? = some x ∧ x < bound :=
  ⟨xs[i], getElem?_pos xs i valid,
    of_decide_eq_true (List.all_eq_true.mp small _ (List.getElem_mem valid))⟩

variable {input : ByteArray} {n limit : Nat} {s : SeqStream}

private theorem budget (ok : seqHeader seqOps bitRead input n limit initialSeq = some (some s)) :
    0 < s.count ∧ s.count ≤ (limit-n)/3 ∧ n ≤ limit := by
  simp [seqHeader, guard, Option.bind_eq_some_iff] at ok
  obtain ⟨fit,head,_,tail⟩ := ok
  split at tail
  · simp [Option.bind_eq_some_iff] at tail
  simp [Option.bind_eq_some_iff] at tail
  obtain ⟨count,_,_,bounded,rest⟩ := tail
  grind

theorem first_request (ok : seqHeader seqOps bitRead input n limit initialSeq = some (some s)) :
    0 < s.count ∧ s.count ≤ (limit-n)/3 ∧ n ≤ limit ∧
    ∃ l o d b c mb lb, FirstRequest s l o d b c mb lb := by
  obtain ⟨pos,room,fit⟩ := budget ok
  obtain ⟨valid,indices⟩ := header_valid initial_valid (by rwa [wordRead_eq])
    (input := input) (litCount := n) (limit := limit) (s := s)
  obtain ⟨l,hl,lit⟩ := valid.1.start indices.1
  obtain ⟨o,ho,off⟩ := valid.2.1.start indices.2.1
  obtain ⟨d,hd,mat⟩ := valid.2.2.start indices.2.2
  obtain ⟨b,hb,boundB⟩ := lookup Wire.mlBits (i := d.symbol) (bound := 17) mat.1 (by decide +kernel)
  obtain ⟨c,hc,boundC⟩ := lookup Wire.llBits (i := l.symbol) (bound := 17) lit.1 (by decide +kernel)
  obtain ⟨mb,hm,smallM⟩ := lookup Wire.mlBase (i := d.symbol) (bound := 2^17) mat.1 (by decide +kernel)
  obtain ⟨lb,hll,smallL⟩ := lookup Wire.llBase (i := l.symbol) (bound := 2^17) lit.1 (by decide +kernel)
  exact ⟨pos,room,fit,l,o,d,b,c,mb,lb,hl,ho,hd,lit.1,off.1,mat.1,hb,hc,hm,hll,
    ⟨Nat.le_of_lt_succ boundB,Nat.le_of_lt_succ boundC⟩,smallM,smallL⟩

/-- An invalid offset width, a truncated field or a length exceeding
    the remaining literals or match room stops the first sequence. -/
def FirstRequest.Bad (s : SeqStream) (o : Entry) (b c mb lb n room : Nat) : Prop :=
  17 < o.symbol ∨ s.left < o.symbol+b+c ∨
  n < lb + bitRead s.input (s.left-(o.symbol+b+c)) c ∨
  room < mb + bitRead s.input (s.left-(o.symbol+b)) b

/-- Rejection precedes both the next-state read and the history update. -/
theorem FirstRequest.reject {l o d : Entry} {b c mb lb room remaining : Nat} {recent : Recent}
    (r : FirstRequest s l o d b c mb lb)
    (bad : FirstRequest.Bad s o b c mb lb n room) :
    seqStep seqOps bitRead s.input s.tables s.states s.left n room recent remaining = none := by
  unfold FirstRequest.Bad at bad
  simp only [seqStep, r.ll, r.off, r.ml, bind, Option.bind_some]
  by_cases ok : o.symbol ≤ 17
  · simp only [guard, if_pos ok, seqOps, three, bind, pure, Option.bind_some,
      r.mlBits, r.llBits, r.mlBase, r.llBase]
    by_cases enough : o.symbol+b+c ≤ s.left
    · have excess : ¬ (lb + bitRead s.input (s.left-(o.symbol+b+c)) c ≤ n ∧
          mb + bitRead s.input (s.left-(o.symbol+b)) b ≤ room) := by omega
      simp only [if_pos enough, Option.bind_some, if_neg excess]
      rfl
    rw [if_neg enough]
    rfl
  rw [guard,if_neg ok]
  rfl

end RegScript.Zstd.Sequence
