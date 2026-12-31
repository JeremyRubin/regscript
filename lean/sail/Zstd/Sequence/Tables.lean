import Zstd.Sequence.Step

/-! Run the three linked sequence_table calls in the order LL, OF,
    ML. The next call consumes the previous call's residual span. Each
    row already installed remains readable at its original address. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure ThreeTables where
  ll : Zstd.Table
  off : Zstd.Table
  ml : Zstd.Table

def readTables (parse : Table.Parser) (mode : Nat) (input : ByteArray) :
    Option (ThreeTables × ByteArray) := do
  let (ll,tail) ← parse 0 (mode/64) input
  let (off,tail) ← parse 1 (mode/16%4) tail
  let (ml,tail) ← parse 2 (mode/4%4) tail
  return (⟨ll,off,ml⟩,tail)

structure TablesReady (u : Registers) (m : RAM) (work : Nat) (v : Registers)
    (z : RAM) (tables : ThreeTables) (tail : ByteArray)
    (setup : TableSetup u m := .plain u m) : Prop extends Fixed u v where
  frame : v 18 = u 10
  out : v 8 = u 13
  base : v 9 = work
  matchPtr : v 19 = work+3072
  offsets : v 21 = work+2048
  count : v 26 = setup.count
  room : v 27 = u 14-setup.literals
  present : setup.offset < u 12
  stable : Stable u m work z setup
  cursor : Cursor u z tail
  ll : Installed u work z 0 tables.ll
  off : Installed u work z 1 tables.off
  ml : Installed u work z 2 tables.ml

def TablesResult (domain : Nat → Prop) (u : Registers) (m : RAM) (work : Nat)
    (decoded : Option (ThreeTables × ByteArray)) (s : Cpu)
    (setup : TableSetup u m := .plain u m) : Prop :=
  match decoded with
  | none => TableFailed domain u m work s setup
  | some (tables,rest) => ∃ n v z, Link.AtPC text domain s n (ZstdPC.block+189) v z ∧
      TablesReady u m work v z tables rest setup

variable {domain : Nat → Prop} {u t : Registers} {m : RAM} {s : Cpu}
  {work fuel : Nat} {parse : Table.Parser}

theorem Region.tables (h : Region domain u m work) (run : Table.Executes parse)
    {previous : Nat → Option Zstd.Table}
    (prior : ∀ i, i < 3 → Available u work m i (previous i))
    {setup : TableSetup u m} {modes : Nat} {bytes : ByteArray}
    (first : Sequences.TableCall u t m (u 11+setup.offset) setup.literals setup.count modes ZstdPC.block)
    (index : setup.offset < u 12) (modeRead : readLE m 1 (u 11+setup.offset) = modes)
    (cur0 : Cursor u setup.ram bytes)
    (hit : Link.AtPC text domain s fuel ZstdPC.table t setup.ram) :
    Link.ThroughFills text domain (fun back =>
      TablesResult domain u m work (readTables (Table.withPrior parse previous) modes bytes) back setup) s := by
  have size := h.dest
  have range := h.input.range
  have byte : modes < 256 := by rw [← modeRead]; exact read_fits _ 1 _
  have ll : Destination u t work 0 :=
    ⟨first.toFixed,first.state,first.data,first.table.trans h.base,first.ll⟩
  have initial : Stable u m work setup.ram setup := fun _ _ _ _ _ => rfl
  have source (i : Nat) (ok : i < 3) := (prior i ok).atCursor h setup
  have start := ll.step h run (previous := previous) (source 0 (by decide)) (by decide)
    (by rw [first.mode]; omega) first.link (.inl rfl) initial cur0 hit
  rw [first.mode] at start
  unfold readTables
  cases len : Table.withPrior parse previous 0 (modes/64) bytes with
  | none =>
    rw [len] at start
    exact start
  | some pair =>
    obtain ⟨lengths,input⟩ := pair
    rw [len] at start
    apply start.bind
    rintro back ⟨n,v,z,same,ok,stored,stable,cur,rows⟩
    obtain ⟨r,call,entry⟩ := zstdOffsetCall ok h.input first same index
      ((stable.mode h index).trans modeRead) (by rw [h.base]; omega)
    rw [h.base] at call
    have dst : Destination u r work 1 :=
      ⟨call.toFixed,call.state,call.data,call.table,call.kind⟩
    have offPrior := (source 1 (by decide)).keep h ll (by decide) (by decide) (by decide) stored
    have read := dst.step h run (previous := previous) offPrior (by decide)
      (by rw [call.mode]; omega) call.link (.inr (.inl rfl)) stable cur entry
    rw [call.mode] at read
    simp only [bind,Option.bind_some]
    cases off : Table.withPrior parse previous 1 (modes/16%4) input with
    | none =>
      rw [off] at read
      exact read
    | some pair =>
      obtain ⟨offsets,input'⟩ := pair
      rw [off] at read
      apply read.bind
      rintro back' ⟨n',v',z',same',ok',keep',stable',cur',rows'⟩
      have lengths' := rows.keep h dst (by decide) (by decide) (by decide) keep'
      obtain ⟨r',call',entry'⟩ := zstdMatchCall ok' h.input call same'
        (fun i lo hi => h.input.source i (by omega) (by omega)) (by omega)
        ((stable'.mode h index).trans modeRead) (by omega)
      have dst' : Destination u r' work 2 :=
        ⟨call'.toFixed,call'.state,call'.data,call'.table,call'.kind⟩
      have mlPrior := (source 2 (by decide)).keep h ll (by decide) (by decide) (by decide) stored
      have mlKept := mlPrior.keep h dst (by decide) (by decide) (by decide) keep'
      have read' := dst'.step h run (previous := previous) mlKept (by decide)
        (by rw [call'.mode]; omega) call'.link (.inr (.inr rfl)) stable' cur' entry'
      rw [call'.mode] at read'
      simp only [Option.bind_some]
      cases ml : Table.withPrior parse previous 2 (modes/4%4) input' with
      | none =>
        rw [ml] at read'
        exact read'
      | some pair =>
        obtain ⟨matchLengths,rest⟩ := pair
        rw [ml] at read'
        apply read'.map
        rintro final ⟨k,p,a,preserved,done,keep,last,tail,entries⟩
        exact ⟨k,p,a,done,call'.toFixed.keep preserved,
          (preserved 18 rfl).trans call'.frame,(preserved 8 rfl).trans call'.out,
          (preserved 9 rfl).trans call'.work,(preserved 19 rfl).trans call'.base,
          (preserved 21 rfl).trans call'.offsets,(preserved 26 rfl).trans call'.count,
          (preserved 27 rfl).trans call'.room,index,last,tail,
          lengths'.keep h dst' (by decide) (by decide) (by decide) keep,
          rows'.keep h dst' (by decide) (by decide) (by decide) keep,entries⟩

theorem Region.plainTables (h : Region domain u m work) (run : Table.Executes parse)
    (fresh : readLE m 1 (u 10+36) = 0)
    (first : FirstTable u m t ZstdPC.block) (present : modeIndex u m < u 12)
    (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM u m)) :
    Link.ThroughFills text domain (fun back => TablesResult domain u m work
      (readTables parse (modeByte u m) (llInput u m)) back) s :=
  h.tables (setup := .plain u m) (previous := fun _ => none) run (fun _ _ => .empty fresh)
    ⟨first.toFixed,first.link,first.state,first.data,first.table,first.ll,first.mode,first.frame,
      first.out,first.work,first.modes,first.count,first.room⟩ present rfl (h.start present) hit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
