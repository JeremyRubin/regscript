import RegScript.Zstd.Sequence.Header

/-! Each sequence starts with three initialized FSE rows.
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

theorem request (valid : s.tables.Valid) (indices : s.states.InRange s.tables) :
    ∃ l o d b c mb lb, FirstRequest s l o d b c mb lb := by
  obtain ⟨l,hl,lit⟩ := valid.1.start indices.1
  obtain ⟨o,ho,off⟩ := valid.2.1.start indices.2.1
  obtain ⟨d,hd,mat⟩ := valid.2.2.start indices.2.2
  obtain ⟨b,hb,boundB⟩ := lookup Wire.mlBits (i := d.symbol) (bound := 17) mat.1 (by decide +kernel)
  obtain ⟨c,hc,boundC⟩ := lookup Wire.llBits (i := l.symbol) (bound := 17) lit.1 (by decide +kernel)
  obtain ⟨mb,hm,smallM⟩ := lookup Wire.mlBase (i := d.symbol) (bound := 2^17) mat.1 (by decide +kernel)
  obtain ⟨lb,hll,smallL⟩ := lookup Wire.llBase (i := l.symbol) (bound := 2^17) lit.1 (by decide +kernel)
  exact ⟨l,o,d,b,c,mb,lb,hl,ho,hd,lit.1,off.1,mat.1,hb,hc,hm,hll,
    ⟨Nat.le_of_lt_succ boundB,Nat.le_of_lt_succ boundC⟩,smallM,smallL⟩

theorem first_request (ok : seqHeader seqOps bitRead input n limit initialSeq = some (some s)) :
    0 < s.count ∧ s.count ≤ (limit-n)/3 ∧ n ≤ limit ∧
    ∃ l o d b c mb lb, FirstRequest s l o d b c mb lb := by
  obtain ⟨pos,room,fit⟩ := budget ok
  obtain ⟨valid,indices⟩ := header_valid initial_valid (by rwa [wordRead_eq])
    (input := input) (litCount := n) (limit := limit) (s := s)
  exact ⟨pos,room,fit,request valid indices⟩

/-- An invalid offset width, a truncated field or a length exceeding
    the remaining literals or match room stops the current sequence. -/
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

namespace FirstRequest

/-- The last command skips the FSE transition entirely. Earlier commands
    read the three suffixes in LL, ML, OF order. -/
def Truncated (s : SeqStream) (l o d : Entry) (b c : Nat) : Prop :=
  s.count ≠ 1 ∧ s.left-(o.symbol+b+c) < l.bits+d.bits+o.bits

def nextStates (s : SeqStream) (l o d : Entry) (b c : Nat) : States :=
  if s.count = 1 then s.states else
    let left := s.left-(o.symbol+b+c)
    ⟨l.base + bitRead s.input (left-l.bits) l.bits,
     o.base + bitRead s.input (left-(l.bits+d.bits+o.bits)) o.bits,
     d.base + bitRead s.input (left-(l.bits+d.bits)) d.bits⟩

def nextLeft (s : SeqStream) (l o d : Entry) (b c : Nat) :=
  let left := s.left-(o.symbol+b+c)
  if s.count = 1 then left else left-(l.bits+d.bits+o.bits)

def literals (s : SeqStream) (o : Entry) (b c lb : Nat) :=
  lb + bitRead s.input (s.left-(o.symbol+b+c)) c

def matchLength (s : SeqStream) (o : Entry) (b mb : Nat) :=
  mb + bitRead s.input (s.left-(o.symbol+b)) b

def offsetValue (s : SeqStream) (o : Entry) : Offset :=
  ⟨2^o.symbol + bitRead s.input (s.left-o.symbol) o.symbol,
    Nat.add_pos_left (Nat.two_pow_pos _) _⟩

def history (s : SeqStream) (o : Entry) (b c lb : Nat) (recent : Recent := initialSeq.recent) : Recent :=
  resolve (offsetValue s o) (literals s o b c lb == 0) recent

def command (s : SeqStream) (l o d : Entry) (b c mb lb : Nat)
    (recent : Recent := initialSeq.recent) : Command :=
  let recent := history s o b c lb recent
  ⟨nextStates s l o d b c, nextLeft s l o d b c, recent,
    ⟨literals s o b c lb, matchLength s o b mb, recent.first⟩⟩

variable {l o d : Entry} {b c mb lb room : Nat}

theorem minimum (r : FirstRequest s l o d b c mb lb) : 3 ≤ mb :=
  of_decide_eq_true (List.all_eq_true.mp (show Wire.mlBase.all (3 ≤ ·) = true by decide +kernel)
    mb (List.mem_of_getElem? r.mlBase))

private theorem historyCheck (recent : Recent) (cmd : Command) :
    ((guard (recent.first ≠ 0) : Option Unit) >>= fun _ => some cmd) =
      if recent.first = 0 then none else some cmd := by
  by_cases zero : recent.first = 0 <;> simp [guard,zero]

open Classical in
theorem outcome (r : FirstRequest s l o d b c mb lb) (live : 0 < s.count)
    (good : ¬Bad s o b c mb lb n room) (recent : Recent := initialSeq.recent) :
    seqStep seqOps bitRead s.input s.tables s.states s.left n room recent (s.count-1) =
      if Truncated s l o d b c then none else
      if (history s o b c lb recent).first = 0 then none else some (command s l o d b c mb lb recent) := by
  unfold Bad at good
  have allowed : o.symbol ≤ 17 := by omega
  have bits : o.symbol+b+c ≤ s.left := by omega
  have lengths : lb + bitRead s.input (s.left-(o.symbol+b+c)) c ≤ n ∧
      mb + bitRead s.input (s.left-(o.symbol+b)) b ≤ room := by omega
  simp only [seqStep, seqOps, three, guard, bind, pure, Option.bind_some, r.ll, r.off, r.ml,
    r.mlBits, r.llBits, r.mlBase, r.llBase, if_pos allowed, if_pos bits, if_pos lengths]
  by_cases last : s.count = 1
  · have complete : ¬ Truncated s l o d b c := fun h => h.1 last
    simp only [if_pos (show s.count-1 = 0 by omega), if_neg complete,
      command, nextStates, nextLeft, if_pos last]
    exact historyCheck (history s o b c lb recent) _
  have more : s.count-1 ≠ 0 := by omega
  by_cases enough : l.bits+d.bits+o.bits ≤ s.left-(o.symbol+b+c)
  · have complete : ¬ Truncated s l o d b c := fun h => Nat.not_lt.mpr enough h.2
    simp only [if_neg more, if_pos enough, Option.bind_some, if_neg complete,
      command, nextStates, nextLeft, if_neg last]
    exact historyCheck (history s o b c lb recent) _
  have short : Truncated s l o d b c := ⟨last,Nat.lt_of_not_ge enough⟩
  simp only [if_neg more, if_neg enough, if_pos short]
  rfl

theorem rejectTransition (r : FirstRequest s l o d b c mb lb) (live : 0 < s.count)
    (short : Truncated s l o d b c) (recent : Recent := initialSeq.recent) :
    seqStep seqOps bitRead s.input s.tables s.states s.left n room recent (s.count-1) =
      none := by
  by_cases bad : Bad s o b c mb lb n room
  · exact r.reject bad
  rw [r.outcome live bad recent,if_pos short]

/-- A complete request can still fail when resolving a repeat distance to zero. -/
theorem step (r : FirstRequest s l o d b c mb lb) (live : 0 < s.count)
    (good : ¬Bad s o b c mb lb n room) (fits : ¬Truncated s l o d b c)
    (recent : Recent := initialSeq.recent) :
    seqStep seqOps bitRead s.input s.tables s.states s.left n room recent (s.count-1) =
      if (history s o b c lb recent).first = 0 then none else some (command s l o d b c mb lb recent) := by
  rw [r.outcome live good recent,if_neg fits]

end FirstRequest
end RegScript.Zstd.Sequence
