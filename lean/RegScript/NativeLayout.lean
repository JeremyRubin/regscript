import RegScript.NativeScan
import RegScript.ScanPrefix
import RegScript.SignatureSite

namespace RegScript.Native.Layout
open Wire VM

/-- The two accumulators in the native layout walk. `selected` is a plain
counter: the C caller asks for the offset of the running SIGSITE. -/
structure Counters where
  next : Nat
  selected : Nat
  deriving DecidableEq, Repr

def header (target pc : Nat) (isLoop : Bool) (c : Counters) : Counters :=
  ⟨if isLoop then c.next else c.next + 1, if pc = target then c.next else c.selected⟩

def closeRepeat (target lo hi base copies ordinal : Nat) (after : Counters) : Counters :=
  let body := after.next - base
  ⟨base + body * copies,
    if lo ≤ target ∧ target < hi then after.selected + body * ordinal else after.selected⟩

/-- Saved layout fields of each enclosing physical REPEAT, innermost first. -/
structure Repeat where
  length : Nat
  base : Nat
  copies : Nat

structure Log where
  counts : Counters
  repeats : List Repeat

/-- The native layout writes accompanying one continuing preflight step. -/
def observe (wire : Bytes) (target : Nat) (ord : Nat → Nat) (s : Scan.State) (log : Log) : Log :=
  if s.pc = s.limit then
    match s.frames, log.repeats with
    | f :: outer, r :: rs =>
      if f.loop then
        ⟨closeRepeat target (f.resume - r.length) f.resume r.base r.copies
          (ord (Scan.loops outer)) log.counts, rs⟩
      else log
    | _, _ => log
  else
    match rangeBytes wire s.pc s.limit with
    | [] => log
    | h :: tail =>
      match CHeader.fromAction h tail with
      | some (.loop count body _) =>
        ⟨header target s.pc true log.counts, ⟨body.length, log.counts.next, count.toNat⟩ :: log.repeats⟩
      | _ => {log with counts := header target s.pc false log.counts}

def run (wire : Bytes) (target : Nat) (ord : Nat → Nat) : Nat → Scan.State → Log → Option Counters
  | 0, _, _ => none
  | fuel+1, s, log =>
    match Scan.step wire s with
    | .inl .complete => some log.counts
    | .inl _ => none
    | .inr next => run wire target ord fuel next (observe wire target ord s log)

private inductive Path (wire : Bytes) (t : Nat) (ord : Nat → Nat) :
    Scan.State → Log → Scan.State → Log → Prop
  | refl (s l) : Path wire t ord s l s l
  | cons {s l mid last after} (h : Scan.step wire s = .inr mid)
      (rest : Path wire t ord mid (observe wire t ord s l) last after) :
      Path wire t ord s l last after

private theorem Path.trans (p : Path w t ord s l mid m) (q : Path w t ord mid m z a) :
    Path w t ord s l z a := by induction p with
  | refl => exact q
  | cons h p ih => exact .cons h (ih q)

private theorem Path.finish (p : Path w t ord s l z a) (done : Scan.step w z = .inl .complete)
    (fuel : Nat) (enough : Scan.run w fuel s = some .complete) :
    run w t ord fuel s l = some a.counts := by
  induction p generalizing fuel with
  | refl =>
    cases fuel with
    | zero => contradiction
    | succ n => simp [run, done]
  | cons h p ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      rw [Scan.run, h] at enough
      rw [run, h]
      exact ih done n enough

/-- A completed interval contributes precisely its expanded width. It
preserves a previous selection if the target is outside, and records an
absolute counter whenever the logical layout identifies the target. -/
private structure Tracks (target lo hi : Nat) (layout : SiteLayout) (before after : Counters) : Prop where
  width : after.next = before.next + layout.width
  outside : target < lo ∨ hi ≤ target → after.selected = before.selected
  found : ∀ idx, layout.index = some idx → lo ≤ target ∧ target < hi ∧ after.selected = before.next + idx

private theorem empty (t pc : Nat) (c : Counters) : Tracks t pc pc ⟨0,none⟩ c c :=
  ⟨by simp, fun _ => rfl, fun _ h => by contradiction⟩

private theorem append {t a b z : Nat} {x y : SiteLayout} {left mid right : Counters}
    (ab : a ≤ b) (bz : b ≤ z) (hx : Tracks t a b x left mid) (hy : Tracks t b z y mid right) :
    Tracks t a z (x.append y) left right := by
  constructor
  · simp [SiteLayout.append, hy.width, hx.width, Nat.add_assoc]
  · intro excluded
    exact (hy.outside (by omega)).trans (hx.outside (by omega))
  · intro idx hit
    cases first : x.index with
    | some j =>
      simp [SiteLayout.append, first] at hit
      obtain ⟨a', b', sel⟩ := hx.found _ first
      exact ⟨a', by omega, by rw [hy.outside (Or.inl b'), sel, hit]⟩
    | none =>
      simp [SiteLayout.append, first] at hit
      obtain ⟨j, hj, rfl⟩ := hit
      obtain ⟨b', z', sel⟩ := hy.found _ hj
      exact ⟨by omega, z', by rw [sel, hx.width, Nat.add_assoc]⟩

private theorem ordinary (t pc endPC : Nat) (c : Counters) (nonempty : pc < endPC) :
    Tracks t pc endPC ⟨1, if pc=t then some 0 else none⟩ c (header t pc false c) := by
  constructor
  · rfl
  · intro ex; simp [header, show pc ≠ t by omega]
  · intro idx h
    split at h <;> try contradiction
    simp_all [header]

private theorem branchHead (t pc start : Nat) (c : Counters) (nonempty : pc < start) :
    Tracks t pc start ⟨1, none⟩ c (header t pc false c) := by
  exact ⟨rfl, fun h => by simp [header, show pc ≠ t by omega], fun _ h => by contradiction⟩

private theorem repeatBody (t pc lo hi copies copy : Nat) (ordinal : Option Nat) (c after : Counters)
    (inner : SiteLayout) (starts : pc < lo) (ends : lo ≤ hi)
    (represents : ∀ n, ordinal = some n → copy = n)
    (tracked : Tracks t lo hi inner (header t pc true c) after) :
    Tracks t pc hi ⟨copies * inner.width, do
        let idx ← inner.index
        let n ← ordinal
        return n * inner.width + idx⟩ c (closeRepeat t lo hi c.next copies copy after) := by
  have body : after.next - c.next = inner.width := by
    have h := tracked.width; change after.next = c.next + inner.width at h; omega
  constructor
  · simp [closeRepeat, body, Nat.mul_comm]
  · intro ex
    have out := tracked.outside (by omega)
    simp [closeRepeat, show ¬(lo ≤ t ∧ t < hi) by omega, out, header, show pc ≠ t by omega]
  · intro idx yes
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at yes
    obtain ⟨j, hj, k, hk, rfl⟩ := yes
    obtain ⟨low, high, select⟩ := tracked.found _ hj
    exact ⟨by omega, high, by simp [closeRepeat, low, high, select, header, body, represents _ hk,
      Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]⟩

private def Slots (ordinal : Nat → Nat) (depth : Nat) (active : List Nat) : Prop :=
  ∀ i v, active[i]? = some v → ordinal (depth+i) = v

private theorem Slots.head (h : Slots ord d xs) (v : Nat) (hv : xs.head? = some v) : ord d = v := by
  cases xs with
  | nil => contradiction
  | cons a more => simpa using h 0 v hv

private theorem Slots.tail (h : Slots ord d xs) : Slots ord (d+1) xs.tail := by
  intro i v hit
  cases xs with
  | nil => simp at hit
  | cons a more =>
    have := h (i+1) v (by simpa using hit)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

private theorem range_path (wire : Bytes) (t : Nat) (ord : Nat → Nat)
    (fuel pc hi : Nat) (fs : List Scan.Saved) (bytes : Bytes) (code : List Instr)
    (parsed : scanRange fuel pc (Scan.ifs fs) (Scan.loops fs) bytes [] = .program code)
    (valid : pc ≤ hi) (bounded : hi ≤ wire.length) (view : rangeBytes wire pc hi = bytes)
    (active : List Nat) (slots : Slots ord (Scan.loops fs) active) (c : Counters) (rs : List Repeat) :
    ∃ after, Path wire t ord ⟨pc, hi, fs⟩ ⟨c,rs⟩ ⟨hi,hi,fs⟩ ⟨after,rs⟩ ∧
      Tracks t pc hi (codeLayout t active code) c after := by
  induction fuel generalizing pc hi fs bytes code active c rs with
  | zero =>
    have width := congrArg List.length view
    simp [rangeBytes, Nat.min_eq_left (show hi-pc ≤ wire.length-pc by omega)] at width
    cases bytes with
    | nil =>
      simp [scanRange] at parsed
      subst code
      have eq : pc = hi := by simp at width; omega
      subst hi; exact ⟨_, .refl .., empty ..⟩
    | cons => simp [scanRange] at parsed
  | succ fuel ih =>
    have width := congrArg List.length view
    simp [rangeBytes, Nat.min_eq_left (show hi-pc ≤ wire.length-pc by omega)] at width
    cases bytes with
    | nil =>
      simp [scanRange] at parsed
      subst code
      have eq : pc = hi := by simp at width; omega
      subst hi; exact ⟨_, .refl .., empty ..⟩
    | cons h tail =>
      have ne : pc ≠ hi := by simp at width; omega
      rw [scanRange] at parsed
      cases fr : frame h tail with
      | none => simp [fr] at parsed
      | some f =>
        have parts := frame_partitions _ _ _ fr
        cases f with
        | success => simp [fr] at parsed
        | op args rest =>
          simp only [fr] at parsed
          obtain ⟨suffix, decoded, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
          obtain ⟨_, remaining, bound⟩ := rangeBytes_split wire pc hi (h :: args) rest valid bounded
            (by simpa [show tail = args ++ rest from parts] using view)
          let start := pc+1+args.length
          have slice : rangeBytes wire start hi = rest := by
            simpa [start, Nat.add_assoc, Nat.add_comm 1] using remaining
          have bound' : start ≤ hi := by simpa [start, Nat.add_assoc, Nat.add_comm 1] using bound
          obtain ⟨after, path, mark⟩ := ih start hi fs rest suffix decoded bound' bounded slice active slots
            (header t pc false c) rs
          refine ⟨after, .cons (mid := ⟨start,hi,fs⟩) ?_ ?_, append (by dsimp [start]; omega) bound'
            (ordinary t pc start c (by dsimp [start]; omega)) mark⟩
          · simp [Scan.step, ne, view, CHeader.fromAction_eq, fr, start]
          · simpa [observe, ne, view, CHeader.fromAction_eq, fr] using path
        | branch cond size yes no rest =>
          by_cases full : Scan.ifs fs ≥ 32
          · simp [fr, full] at parsed
          simp only [fr, full, ↓reduceIte] at parsed
          cases hy : scanRange fuel (pc+size) (Scan.ifs fs+1) (Scan.loops fs) yes [] <;> simp only [hy] at parsed
          case malformed => contradiction
          case success => contradiction
          case program yc =>
            cases hn : scanRange fuel (pc+size+yes.length) (Scan.ifs fs+1) (Scan.loops fs) no [] <;>
              simp only [hn] at parsed
            case malformed => contradiction
            case success => contradiction
            case program nc =>
              obtain ⟨suffix, decoded, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
              obtain ⟨pre, plen, part⟩ := parts
              obtain ⟨_, rem, sh⟩ := rangeBytes_split wire pc hi (h :: pre) (yes ++ (no ++ rest))
                valid bounded (by simpa [part] using view)
              have len : (h :: pre).length = size := by simp; omega
              rw [len] at rem sh
              obtain ⟨left, rem, lh⟩ := rangeBytes_split _ _ _ _ _ sh bounded rem
              obtain ⟨right, suffixRange, rh⟩ := rangeBytes_split _ _ _ _ _ lh bounded rem
              let start := pc+size
              let split := start+yes.length
              let stop := split+no.length
              let pushed := Scan.Saved.mk false stop hi :: fs
              obtain ⟨cy, py, ty⟩ := ih start split pushed yes yc (by simpa [start,pushed,Scan.ifs,Scan.loops] using hy)
                (by dsimp [split]; omega) (Nat.le_trans lh bounded) left active
                (by simpa [pushed,Scan.loops] using slots) (header t pc false c) rs
              obtain ⟨cn, pn, tn⟩ := ih split stop pushed no nc (by simpa [split,start,pushed,Scan.ifs,Scan.loops] using hn)
                (by dsimp [stop]; omega) (Nat.le_trans rh bounded) right active
                (by simpa [pushed,Scan.loops] using slots) cy rs
              obtain ⟨cz, pz, tz⟩ := ih stop hi fs rest suffix decoded rh bounded suffixRange active slots cn rs
              have switched : Path wire t ord ⟨split,split,pushed⟩ ⟨cy,rs⟩ ⟨stop,stop,pushed⟩ ⟨cn,rs⟩ := by
                by_cases nonempty : split < stop
                · refine .cons (mid := ⟨split,stop,pushed⟩) ?_ ?_
                  · simp [Scan.step,pushed,nonempty]
                  · cases rs <;> simpa [observe,pushed] using pn
                · have same : split = stop := by dsimp [stop] at *; omega
                  simpa only [same] using pn
              have popped : Path wire t ord ⟨stop,stop,pushed⟩ ⟨cn,rs⟩ ⟨hi,hi,fs⟩ ⟨cz,rs⟩ := by
                refine .cons (mid := ⟨stop,hi,fs⟩) ?_ ?_
                · simp [Scan.step,pushed]
                · cases rs <;> simpa [observe,pushed] using pz
              have starts : pc < start := by dsimp [start]; omega
              refine ⟨cz, .cons (mid := ⟨start,split,pushed⟩) ?_ ?_,
                append (a := pc) (b := stop) (by dsimp [stop, split, start]; omega) rh
                  (append (a := pc) (b := start) (z := stop) (by omega) (by dsimp [stop,split]; omega) (branchHead t pc start c starts)
                    (append (a := start) (b := split) (z := stop) (by dsimp [split]; omega) (by dsimp [stop]; omega) ty tn)) tz⟩
              · simp [Scan.step,ne,view,CHeader.fromAction_eq,fr,full,start,split,stop,pushed]
              · simpa [observe,ne,view,CHeader.fromAction_eq,fr] using py.trans (switched.trans popped)
        | loop count body rest =>
          by_cases full : Scan.loops fs ≥ 4
          · simp [fr, full] at parsed
          simp only [fr, full, ↓reduceIte] at parsed
          cases hb : scanRange fuel (pc+3) (Scan.ifs fs) (Scan.loops fs+1) body [] <;> simp only [hb] at parsed
          case malformed => contradiction
          case success => contradiction
          case program bc =>
            obtain ⟨suffix, decoded, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
            obtain ⟨pre, plen, part⟩ := parts
            obtain ⟨_, rem, sh⟩ := rangeBytes_split wire pc hi (h :: pre) (body ++ rest)
              valid bounded (by simpa [part] using view)
            simp only [List.length_cons,plen] at rem sh
            obtain ⟨inside, afterBody, bh⟩ := rangeBytes_split _ _ _ _ _ sh bounded rem
            let start := pc+3
            let stop := start+body.length
            let pushed := Scan.Saved.mk true stop hi :: fs
            let saved := Repeat.mk body.length c.next count.toNat :: rs
            obtain ⟨cb, pb, tb⟩ := ih start stop pushed body bc (by simpa [start,pushed,Scan.ifs,Scan.loops] using hb)
              (by dsimp [stop]; omega) (Nat.le_trans bh bounded) inside active.tail
              (by simpa [pushed,Scan.loops] using slots.tail) (header t pc true c) saved
            let closed := closeRepeat t start stop c.next count.toNat (ord (Scan.loops fs)) cb
            obtain ⟨cr, pr, tr⟩ := ih stop hi fs rest suffix decoded bh bounded afterBody active slots closed rs
            have popped : Path wire t ord ⟨stop,stop,pushed⟩ ⟨cb,saved⟩ ⟨hi,hi,fs⟩ ⟨cr,rs⟩ := by
              refine .cons (mid := ⟨stop,hi,fs⟩) ?_ ?_
              · simp [Scan.step,pushed]
              · simpa [observe,pushed,saved,closed,stop] using pr
            refine ⟨cr, .cons (mid := ⟨start,stop,pushed⟩) ?_ ?_,
              append (by dsimp [stop,start]; omega) bh
                (repeatBody t pc start stop count.toNat (ord (Scan.loops fs)) active.head? c cb _
                  (by dsimp [start]; omega) (by dsimp [stop]; omega) slots.head tb) tr⟩
            · simp [Scan.step,ne,view,CHeader.fromAction_eq,fr,full,start,stop,pushed]
            · simpa [observe,ne,view,CHeader.fromAction_eq,fr,saved] using pb.trans popped

/-- The native cursor walk does a single physical pass. Its final expanded
width and selected index agree with the logical layout at every admitted
program and every reachable instruction offset. Unused ordinal slots can
contain arbitrary values. -/
theorem run_program (wire : Bytes) (code : List Instr) (parsed : scan wire = .program code)
    (target : Nat) (active : List Nat) (ordinal : Nat → Nat)
    (slots : ∀ i v, active.reverse[i]? = some v → ordinal i = v) :
    ∃ after, run wire target ordinal (74*wire.length+2) (Scan.initial wire) ⟨⟨0,0⟩,[]⟩ = some after ∧
      after.next = (codeLayout target active.reverse code).width ∧
      ∀ idx, (ExecFrame.mk code wire.length active).siteAt target = some idx → after.selected = idx := by
  obtain ⟨after,path,tracked⟩ := range_path wire target ordinal wire.length 0 wire.length [] wire code
    parsed (Nat.zero_le _) (Nat.le_refl _) (by simp [rangeBytes]) active.reverse
    (by simpa [Slots,Scan.loops] using slots) ⟨0,0⟩ []
  refine ⟨after,path.finish (by simp [Scan.step]) _ ?_, by simpa using tracked.width, ?_⟩
  · simpa [Scan.classify,Scan.initial,parsed,PreflightResult.ofScan] using Scan.classify_eq wire
  · intro idx h
    simpa using (tracked.found idx h).2.2

end RegScript.Native.Layout
