import RegScript.RVProofs
import RegScript.CSource.Witness.Tests
import RegScript.Zstd.Header.Table
import RegScript.Zstd.Sequence.Resident
import RegScript.ZstdDecode
import RegScript.ZstdFseState
import RegScript.ZstdSequences
import ReleaseImage

/-! Load the standalone Sail checks with the Lake verifier modules first.
Compare the imported C control guard and Zstd FSE reader with the linked
image. Compare all three tables and the initial sequence state from
the direct decoder entry with the reference sequence header and first
command through output and the terminal literal run. -/
namespace RegScript.RV64.SailProof

open Verifier CSource.Witness.Check

/-- Starting after the optional annex, the linked depth, width and
version checks agree with the imported C condition on every control
buffer. A failure returns false using the two saved stack slots. A
success reaches the first instruction after the guard. No empty control
buffer needs a mapped address. Both paths preserve RAM. -/
theorem control_agrees {s : Cpu} {domain : Nat → Prop} {v : Registers}
    {m : RAM} {fuel pc : Nat} (hit : Link.AtPC text domain s fuel 284 v m)
    (locals : Locals) (auth : Authenticate) (len : v 14 = locals.control.length)
    (bytes : ∀ b rest, locals.control = b :: rest →
      v 5 < 2^64 ∧ Mapped domain 1 (v 5) ∧ readLE m 1 (v 5) = b.toNat)
    (room : v 2+464 < 2^64) (stack : Mapped domain 16 (v 2+448))
    (link : readLE m 8 (v 2+456) = address pc) :
    ∃ reject steps u, test locals auth plan.badControl = some reject ∧ steps ≤ 16 ∧
      (if reject then u 10 = 0 ∧ u 2 = v 2+464 ∧ u 8 = readLE m 8 (v 2+448) ∧
          Link.AtPC text domain s (fuel+steps) pc u m
        else Link.AtPC text domain s (fuel+steps) 294 u m) := by
  have depth := control_depth hit
  rw [len] at depth
  by_cases short : locals.control.length ≤ 4097
  · rw [if_pos short] at depth
    have width := control_width depth
    rw [show put (put (put v 13 4096) 13 4097) 17 0 14 = locals.control.length from len] at width
    by_cases aligned : locals.control.length % 32 = 1
    · rw [if_pos aligned] at width
      obtain ⟨b,rest,buf⟩ : ∃ b rest, locals.control = b :: rest := by
        cases h : locals.control with
        | nil => simp [h] at aligned
        | cons b rest => exact ⟨b,rest,rfl⟩
      obtain ⟨fits,mapped,byte⟩ := bytes b rest buf
      have tag := control_version width fits mapped byte
      have eq : b.toNat = 0xdb ↔ b = 0xdb := @UInt8.toNat_inj b 0xdb
      by_cases current : b = 0xdb
      · rw [if_pos (eq.mpr current)] at tag
        refine ⟨false,10,_,?_,by decide,tag⟩
        rw [control, validControl, decide_eq_true short, aligned, buf, current]
        rfl
      rw [if_neg (mt eq.mp current)] at tag
      obtain ⟨u,returned⟩ := control_reject (control_mismatch tag) rfl room stack link
      refine ⟨true,16,u,?_,by decide,returned⟩
      rw [control, validControl, decide_eq_true short, aligned, buf]
      simp [current]
    rw [if_neg aligned] at width
    obtain ⟨u,returned⟩ := control_reject width rfl room stack link
    refine ⟨true,12,u,?_,by decide,returned⟩
    simp [control,validControl,aligned]
  rw [if_neg short] at depth
  obtain ⟨u,returned⟩ := control_reject depth rfl room stack link
  refine ⟨true,9,u,?_,by decide,returned⟩
  simp [control,validControl,short]

namespace ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Zstd (bitRead readFse)

variable {domain : Nat → Prop} {w t z : Registers} {m b : RAM} {input : ByteArray}
  {initial : Array Nat} {s : Cpu} {fuel pc : Nat}

/-- The recovered C builder and the wire decoder agree on the exact
    signed halfwords supplied by the machine. Execution of the linked
    builder itself starts at the end of this proof. -/
theorem BuilderInput.agrees (call : BuilderInput domain w m t z b)
    (h : ReaderInput domain w m) (valid : log w m ≤ w 13)
    (room : 2^w 13 ≤ initial.size) (len : size w m = input.size)
    (away : w 12+4 ≤ src w m ∨ src w m+size w m ≤ w 12)
    (bytes : ∀ i, i < input.size → (m (src w m + i)).toNat = Zstd.byteAt input i) :
    ∃ counts table, Accounts w z (committedInput z b) counts ∧
      Zstd.BuildFse.Valid (log w m) counts.toList ∧
      Zstd.buildFse (log w m) counts.toList = some table ∧
      Zstd.BuildFse.invoke (log w m) counts.toList initial = some table ∧
      readFse bitRead input (w 13) (w 14) =
        some (table,input.extract (input.size - z 9) input.size) := by
  obtain ⟨first,counts,acc,decoded⟩ := call.wire h len away bytes
  have normalized := Zstd.Header.Fse.builder_valid h.alphabet
    (show 5 ≤ log w m by unfold log; omega) (Nat.le_trans valid h.maxLog)
    (by rw [acc.nonzero]; exact call.enough) decoded
  obtain ⟨table,actual,spec⟩ := Zstd.BuildFse.build_fse normalized initial
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) valid) room)
  rw [Zstd.nativeBuildFse_eq] at spec
  have := call.state.consumed
  have := call.state.endPtr
  have present : 4 ≤ input.size*8 := by omega
  refine ⟨counts,table,call.committed acc,normalized,spec,actual,?_⟩
  simp [readFse,Zstd.readFseWith,Zstd.forward,guard,present,← first,valid,
    ZstdFse.size,decoded,spec]

private theorem LateFailure.reject (bad : LateFailure domain w m) (h : ReaderInput domain w m)
    (nonempty : size w m ≠ 0) (valid : log w m ≤ w 13) (len : size w m = input.size)
    (away : w 12+4 ≤ src w m ∨ src w m+size w m ≤ w 12)
    (bytes : ∀ i, i < input.size → (m (src w m + i)).toNat = Zstd.byteAt input i) :
    readFse bitRead input (w 13) (w 14) = none := by
  obtain ⟨first,reason⟩ := bad.wire h nonempty len away bytes
  have present : 4 ≤ input.size*8 := by omega
  rcases reason with fail | ⟨counts,stop,decoded,few⟩
  · simp [readFse,Zstd.readFseWith,Zstd.forward,guard,present,← first,valid,ZstdFse.size,fail]
  have empty : Zstd.buildFse (log w m) counts = none := by
    cases ok : Zstd.buildFse (log w m) counts with
    | none => rfl
    | some table =>
      simp only [Zstd.buildFse,Zstd.buildWith,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,_,active,_⟩ := ok
      simp [guard] at active
      omega
  simp [readFse,Zstd.readFseWith,Zstd.forward,guard,present,← first,valid,ZstdFse.size,decoded,empty]

private theorem rejectFirst (bad : size w m = 0 ∨ src w m = 0 ∨ w 13 < log w m)
    (nonnull : size w m ≠ 0 → src w m ≠ 0) (len : size w m = input.size)
    (bytes : ∀ i, i < input.size → (m (src w m + i)).toNat = Zstd.byteAt input i) :
    readFse bitRead input (w 13) (w 14) = none := by
  by_cases empty : size w m = 0
  · have missing : input.size = 0 := by omega
    have short : Zstd.forward bitRead input 0 4 = none := by
      simp [Zstd.forward,guard,missing]
      <;> rfl
    rw [readFse,Zstd.readFseWith,short]
    rfl
  have first := (inputNibbles len empty bytes).1
  have high : ¬bitRead input 0 4 + 5 ≤ w 13 := by
    have := nonnull empty
    unfold log at bad
    omega
  simp [readFse,Zstd.readFseWith,Zstd.forward,guard,high,show 4 ≤ input.size*8 by omega]

/-- The failure case has returned to the caller. The success case
    has committed the input cursor and entered the table builder. -/
def ReaderResult (domain : Nat → Prop) (w : Registers) (m : RAM) (fuel pc : Nat)
    (input : ByteArray) (initial : Array Nat) (decoded : Option (Zstd.Table × ByteArray))
    (back : Cpu) : Prop :=
  ∃ n, n ≤ fuel+7254 ∧
    match decoded with
    | none => ∃ b, Returned domain back n pc w b 0 ∧
        (∀ i, w 10 ≤ i → i < w 10+16 → b i = m i) ∧
        (∀ i, (i < w 2-320 ∨ w 2 ≤ i) → (i < w 12 ∨ w 12+4 ≤ i) → b i = m i)
    | some (table,rest) => ∃ t z b counts, BuilderInput domain w m t z b ∧
        log w m ≤ w 13 ∧ Accounts w z (committedInput z b) counts ∧
        Zstd.BuildFse.Valid (log w m) counts.toList ∧
        Zstd.buildFse (log w m) counts.toList = some table ∧
        Zstd.BuildFse.invoke (log w m) counts.toList initial = some table ∧
        rest = input.extract (input.size - z 9) input.size ∧
        Link.AtPC text domain back n 9204 (buildRegs z 9011) (committedInput z b)

/-- Compare the actual linked read_fse instructions with the parsed
    C declaration and the wire reader for any legal input span. The
    memset continuation ranges over every ABI-compliant host return.
    The result specifies the call to build_fse, including its expected
    table, without assuming that its machine instructions produce it. -/
theorem read_fse_to_builder (h : ReaderInput domain w m)
    (hit : Link.AtPC text domain s fuel 9011 w m) (link : w 1 = address pc)
    (nonnull : size w m ≠ 0 → src w m ≠ 0) (len : size w m = input.size)
    (bytes : ∀ i, i < input.size → (m (src w m + i)).toNat = Zstd.byteAt input i)
    (away : w 12+4 ≤ src w m ∨ src w m+size w m ≤ w 12)
    (cursor : w 12+4 ≤ w 10 ∨ w 10+16 ≤ w 12) (room : 2^w 13 ≤ initial.size) :
    let decoded := Zstd.wireReadFse bitRead input (w 13) (w 14)
    Zstd.Header.Fse.invoke input (w 13) (w 14) initial = some decoded ∧
      Link.ThroughFills text domain (ReaderResult domain w m fuel pc input initial decoded) s := by
  dsimp only
  rw [← Zstd.readFse_eq]
  constructor
  · rw [Zstd.Header.Fse.read_fse _ _ _ _ h.maxLog h.alphabet room,
      Zstd.nativeReadFse_eq,Zstd.wordRead_eq]
  have run := zstdReadFse h hit link
  have above := h.frame.above
  split at run
  · next bad =>
    rw [rejectFirst bad nonnull len bytes]
    exact .done ⟨fuel+35,by omega,saved w m,run,
      fun i lo _ => saved.outside h.frame i (.inr (by omega)),
      fun i lo _ => saved.outside h.frame i (by have := h.frame.top; omega)⟩
  next ok =>
    have valid : log w m ≤ w 13 := by omega
    apply run.map
    rintro back ⟨n,bound,⟨b,returned,keep,bad⟩ | ⟨t,z,b,call,atBuilder⟩⟩
    · rw [bad.reject h (by omega) valid len away bytes]
      have same (i : Nat) (lo : i < w 2-320 ∨ w 2 ≤ i) (away : i < w 12 ∨ w 12+4 ≤ i) : b i = m i := by
        have := h.frame.top
        have outside : i < sp w+14 ∨ sp w+120 ≤ i := by omega
        rw [keep i outside,initRAM.keep w m i outside away]
        exact saved.outside h.frame i (by have := h.frame.top; omega)
      exact ⟨n,by omega,b,returned,fun i lo hi => same i (by omega) (by omega),same⟩
    obtain ⟨counts,table,acc,normalized,spec,build,read⟩ := call.agrees h valid room len away bytes
    rw [read]
    exact ⟨n,by omega,t,z,b,counts,call,valid,acc,normalized,spec,build,rfl,atBuilder⟩

/-- End-to-end comparison of read_fse including its linked build_fse
    call. The table is read back from RAM at the caller's address.
    No initial table bytes or host-clobbered registers are prescribed. -/
theorem read_fse_agrees (h : ReaderInput domain w m) (space : Storage domain w m)
    (hit : Link.AtPC text domain s fuel 9011 w m) (link : w 1 = address pc)
    (nonnull : size w m ≠ 0 → src w m ≠ 0) (len : size w m = input.size)
    (bytes : ∀ i, i < input.size → (m (src w m + i)).toNat = Zstd.byteAt input i)
    (room : 2^w 13 ≤ initial.size) :
    let decoded := Zstd.wireReadFse bitRead input (w 13) (w 14)
    Zstd.Header.Fse.invoke input (w 13) (w 14) initial = some decoded ∧
      Link.ThroughFills text domain (ReaderReturn domain w m pc input decoded) s := by
  obtain ⟨source,run⟩ := read_fse_to_builder h hit link nonnull len bytes
    space.away space.separate room
  refine ⟨source,run.map ?_⟩
  rintro back ⟨n,_,out⟩
  unfold ReaderReturn
  cases eq : Zstd.wireReadFse bitRead input (w 13) (w 14) with
  | none =>
    rw [eq] at out
    exact ⟨n,out⟩
  | some pair =>
    obtain ⟨table,rest⟩ := pair
    rw [eq] at out
    obtain ⟨t,z,b,counts,call,limit,acc,valid,spec,_,tail,build⟩ := out
    exact ⟨z 9,tail,call.finish h space link limit valid acc spec build⟩

end

end ZstdOp.Fse

namespace ZstdOp.Block

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- The first compressed sequence table is a tail call to read_fse.
    Instantiate its input from the original block bytes. Rejection
    unwinds the block, and success reaches the next table with the
    literal-length entries and the exact remaining input. -/
theorem first_fse_agrees {domain : Nat → Prop} {w t : Registers} {m : RAM}
    {s : Cpu} {fuel pc : Nat} {initial : Array Nat}
    (hit : Link.AtPC text domain s fuel 8697 t (tableRAM w m))
    (h : Input domain w) (link : w 1 = address pc) (call : FirstTable w m t 6833)
    (mode : modeByte w m/64 = 2) (present : modeIndex w m < w 12)
    (space : FirstStorage domain w m) (room : 512 ≤ initial.size)
    (rom : Link.Rodata domain dataAddress rodata m)
    (away : dataAddress+rodata.length ≤ sp w ∨ w 2 ≤ dataAddress) :
    let decoded := Zstd.wireReadFse Zstd.bitRead (llInput w m) 9 36
    Zstd.Header.Fse.invoke (llInput w m) 9 36 initial = some decoded ∧
      Link.ThroughFills text domain (FirstReturn domain w t m pc decoded) s := by
  obtain ⟨u,args,ret,reader⟩ := zstdFirstReader hit h call mode
    (by have := space.bound; omega) rom away
  have ready := call.readerSetup h args reader present space
  obtain ⟨spec,run⟩ := Fse.read_fse_agrees ready.reader ready.storage reader ret
    ready.nonnull ready.len ready.bytes (initial := initial) (by rw [ready.maxLog]; exact room)
  rw [ready.maxLog,ready.alphabet] at spec run
  exact ⟨spec,run.map fun _ back => call.readerReturn h link args present space back⟩

end ZstdOp.Block

namespace ZstdOp

noncomputable section

variable {table : Zstd.Table} {p i alphabet maxLog : Nat} {m : RAM}

/-- A sequence state indexes four bytes in the returned table. The
    symbol fits the alphabet and every suffix of the indicated width
    selects another initialized row of the same table. -/
theorem Build.TableAt.transition (rows : Build.TableAt p m table)
    (valid : table.Valid alphabet maxLog) (state : i < 2^table.log) :
    let addr := p + 4 * i
    readLE m 1 (addr + 2) < alphabet ∧
    readLE m 1 (addr + 3) ≤ maxLog ∧
    ∀ suffix < 2 ^ readLE m 1 (addr + 3),
      readLE m 2 addr + suffix < table.entries.size := by
  obtain ⟨e,get,sym,width,range⟩ := valid.start state
  obtain ⟨base,symbol,bits⟩ := rows.2 i e get
  dsimp only
  rw [base,symbol,bits,rows.1]
  exact ⟨sym,Nat.le_trans width valid.1,fun suffix fits => by omega⟩

/-- The predefined path has no input header. The recovered C builder
    on arbitrary prior workspace bytes gives the linked table. -/
theorem Block.FirstDefault.agrees {w : Registers} {a : RAM}
    (done : Block.FirstDefault w m a table)
    (initial : Array Nat) (room : 64 ≤ initial.size) :
    Zstd.BuildFse.invoke 6 Zstd.Wire.llDefault initial = some table ∧
    table.Valid 36 6 := by
  have built := done.wire
  rw [← Zstd.buildFse_eq] at built
  refine ⟨Zstd.BuildFse.of_native (by decide) ?_ initial room, Zstd.buildFse_valid built⟩
  rw [Zstd.nativeBuildFse_eq,built]

end

end ZstdOp

namespace ZstdOp

open WordEncoding (Byte)

/-- Three requests from seqHeader with the fresh decoder's empty history.
    Only the proof fields of the checked sequence table are erased. -/
noncomputable def sequenceTable (index mode : Nat) (input : ByteArray) :=
  (Zstd.seqTable Zstd.seqOps Zstd.bitRead input mode (Table.alphabet index)
    (Table.maxLog index) (Table.defaultLog index) (Table.defaultFreq index) none).map
      fun (table,rest) => (table.toTable,rest)

private theorem seqPredefined (index : Nat) (input : ByteArray) {table : Zstd.Table}
    (built : Zstd.wireBuildFse (Table.defaultLog index) (Table.defaultFreq index) = some table) :
    sequenceTable index 0 input = some (table,input) := by
  rw [← Zstd.buildFse_eq] at built
  simp only [sequenceTable,Zstd.seqTable,Zstd.seqOps,Zstd.seqBuild,Zstd.buildChecked,
    Option.attach_eq_some (Zstd.buildFse _ _) ⟨table,built⟩,bind,pure,Option.bind_some]
  rfl

private theorem seqCompressed (index : Nat) (input : ByteArray) :
    sequenceTable index 2 input =
      Zstd.wireReadFse Zstd.bitRead input (Table.maxLog index) (Table.alphabet index) := by
  rw [← Zstd.readFse_eq]
  cases eq : Zstd.readFse Zstd.bitRead input (Table.maxLog index) (Table.alphabet index) with
  | none =>
    simp only [sequenceTable,Zstd.seqTable,Zstd.seqOps,Zstd.seqCustom,Zstd.customChecked,
      Option.attach_eq_none_iff.mpr eq,bind,Option.bind_none]
    rfl
  | some pair =>
    obtain ⟨table,rest⟩ := pair
    simp only [sequenceTable,Zstd.seqTable,Zstd.seqOps,Zstd.seqCustom,Zstd.customChecked,
      Option.attach_eq_some (Zstd.readFse _ _ _ _) ⟨(table,rest),eq⟩,bind,pure,Option.bind_some]
    rfl

private theorem seqSingle (index : Nat) (input : ByteArray) :
    sequenceTable index 1 input =
      if input.size = 0 ∨ Table.alphabet index ≤ Zstd.byteAt input 0 then none
      else some (⟨0, #[⟨0,Zstd.byteAt input 0,0⟩]⟩,input.extract 1 input.size) := by
  by_cases empty : input.size = 0
  · have read : Zstd.le input 0 1 = none := by
      rw [Zstd.le,guard,if_neg (by omega)]
      rfl
    simp [sequenceTable,Zstd.seqTable,read,empty]
  have read : Zstd.le input 0 1 = some (Zstd.byteAt input 0) := by
    simp [Zstd.le,Zstd.little,guard,show 1 ≤ input.size by omega]
  by_cases high : Table.alphabet index ≤ Zstd.byteAt input 0
  · simp [sequenceTable,Zstd.seqTable,read,guard,high,Nat.not_lt.mpr high]
  simp [sequenceTable,Zstd.seqTable,read,guard,high,empty,Nat.lt_of_not_ge high,Zstd.rleTable]

/-- The generic table contract is realized by the linked routine for
    every supported alphabet, any mode and any remaining input. -/
theorem sequenceTable_agrees : Table.Executes sequenceTable := by
  intro domain s fuel pc w m input site link small hit
  have cases : w 14 = 0 ∨ w 14 = 1 ∨ w 14 = 2 ∨ w 14 = 3 := by omega
  rcases cases with zero | single | custom | reuse
  · obtain ⟨table,built,reply⟩ := site.predefined link zero hit
    rw [zero,seqPredefined _ input built]
    exact .done reply
  · rw [single,seqSingle]
    exact .done (site.symbol link hit single)
  · rw [custom,seqCompressed]
    obtain ⟨t,call,entry,ret,h,space,pos,len⟩ := site.reader link custom hit
    let initial := Array.ofFn fun i : Fin (2^t 13) => readLE m 1 (w 12 + 4 * i.val + 2)
    obtain ⟨_,run⟩ := Fse.read_fse_agrees h space entry ret (fun _ => pos) len
      (by rw [call.source]; exact site.bytes) (initial := initial) (by simp [initial])
    rw [call.max,call.size] at run
    exact run.map fun _ reply => site.afterReader call reply
  rw [reuse,show sequenceTable (w 13) 3 input = none from rfl]
  exact .done (site.reuse link hit reuse)

private theorem llSingle (u : Registers) (a : RAM) :
    let input := Block.llInput u a
    let sym := Block.llSymbol u a
    sequenceTable 0 1 input =
      if input.size = 0 ∨ 36 ≤ sym then none
      else some (⟨0, #[⟨0,sym,0⟩]⟩,input.extract 1 input.size) := by
  dsimp only
  rw [seqSingle,show Table.alphabet 0 = 36 from rfl]
  by_cases empty : (Block.llInput u a).size = 0
  · rw [if_pos (.inl empty),if_pos (.inl empty)]
  have byte : Zstd.byteAt (Block.llInput u a) 0 = Block.llSymbol u a := by
    rw [Block.llInput.byte u a 0 (by omega),Block.llSymbol,readLE]
    simp [readLE]
  rw [byte]

private theorem DirectFirst.agrees {domain : Nat → Prop} {v w u t : Registers} {m a : RAM}
    {s : Cpu} {pc : Nat} (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (hit : Link.AtPC text domain s 240 8697 t (Block.tableRAM u (frameRAM v a))) :
    let mode := Block.modeByte u (frameRAM v a)/64
    let input := Block.llInput u (frameRAM v a)
    Link.ThroughFills text domain (DirectFseResult domain v m pc (sequenceTable 0 mode input)) s := by
  intro mode input
  have small : mode < 4 := by
    have : Block.modeByte u (frameRAM v a) < 256 := read_fits _ 1 _
    unfold mode
    omega
  have cases : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  rcases cases with zero | single | custom | repeatMode
  · obtain ⟨table,built,reply⟩ := ctx.predefined h pc hit zero
    rw [zero,seqPredefined 0 input built]
    exact .done reply
  · rw [single,llSingle]
    exact .done (ctx.symbol h link hit single)
  · rw [custom,seqCompressed,show Table.maxLog 0 = 9 from rfl,
      show Table.alphabet 0 = 36 from rfl]
    let initial := Array.ofFn fun i : Fin 512 =>
      readLE (Block.tableRAM u (frameRAM v a)) 1 (v 10 + 4 * i.val + 2)
    obtain ⟨_,run⟩ := Block.first_fse_agrees hit ctx.input ctx.call.link ctx.first
      custom ctx.present ctx.layout.space (initial := initial) (by simp [initial])
      ctx.layout.rom ctx.layout.away
    unfold input
    generalize Zstd.wireReadFse Zstd.bitRead (Block.llInput u (frameRAM v a)) 9 36 = decoded
      at run ⊢
    exact run.map fun _ reply => ctx.finish h link reply
  rw [repeatMode,show sequenceTable 0 3 input = none from rfl]
  exact .done (ctx.repeatMode h link hit repeatMode)

open Classical in
/-- Public decoder entry with raw or repeated literals and any
    literal-length table mode. The size or sequence header can reject first.
    Otherwise the first seqTable result determines whether to return false to
    the public caller or resume with the installed table and exact tail. -/
theorem zstdDirectLiteralLengths {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {pc n tag : Nat} {f : RunForm} {head : Byte} {tail data : List Byte}
    (entry : Ready s v (ptr 6551)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : DirectStorage domain v m) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (many : head.toNat ≠ 0) :
    let body := f.header tag n ++ (data ++ head::tail)
    let decoded := if v 14 < body.length ∨ Block.badSequence (v 14-n) head tail then none
      else tail[Block.directExtra head]?.bind fun mode =>
        sequenceTable 0 (mode.toNat/64) (Block.directTail head tail)
    Link.ThroughFills text domain (DirectFseResult domain v m pc decoded) s := by
  exact zstdEnterSequences (fun mode => sequenceTable 0 (mode/64))
    (DirectFseResult domain v m pc) entry ram link h space plain fits payload many
    (fun _ failure => failure) (fun ctx _ _ _ _ hit => ctx.agrees h.toDirectEntry link hit)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Erase table proof fields while keeping every decoded row. -/
def projectSequence (stream : Zstd.SeqStream) : SequenceStart :=
  ⟨stream.input,
   ⟨stream.tables.ll.toTable,stream.tables.of.toTable,stream.tables.ml.toTable⟩,
   stream.states.ll,stream.states.of,stream.states.ml,stream.left,stream.count⟩

def readSequenceStart (input : ByteArray) (modes count : Nat) : Option SequenceStart := do
  let (tables,tail) ← Block.readTables sequenceTable modes input
  let left ← Zstd.startBits tail
  let (l,o,m,left) ← Zstd.three Zstd.bitRead tail left tables.ll.log tables.off.log tables.ml.log
  return ⟨tail,tables,l,o,m,left,count⟩

def seqIntro (input : ByteArray) (room : Nat) : Option (Nat × Nat × ByteArray) := do
  let head ← Zstd.le input 0 1
  let (count,pos) ← Zstd.seqCount input head
  guard (0 < count ∧ count ≤ room/3)
  let modes ← Zstd.le input pos 1
  guard (modes%4 = 0)
  return (count,modes,input.extract (pos+1) input.size)

/-- A nonzero sequence marker requires room for at least one match.
    Consequently even an excessive literal count fails the split parser,
    since truncated subtraction then leaves it no room for a match. -/
theorem seqHeader_parts (input : ByteArray) (litCount limit head : Nat)
    (first : Zstd.le input 0 1 = some head) (many : head ≠ 0) :
    (Zstd.seqHeader Zstd.seqOps Zstd.bitRead input litCount limit Zstd.initialSeq).map
        (Option.map projectSequence) =
      (seqIntro input (limit-litCount)).bind fun (count,modes,bytes) =>
        (readSequenceStart bytes modes count).map some := by
  by_cases fits : litCount ≤ limit
  · simp only [Zstd.seqHeader,seqIntro,readSequenceStart,Block.readTables,sequenceTable,
      Option.bind_map,guard,if_pos fits,first,if_neg many,
      bind,pure,Option.bind_some,Option.map_bind,Option.bind_assoc,Option.map_some,Function.comp_def]
    rfl
  have fail (count : Nat) : ¬(0 < count ∧ count ≤ (limit-litCount)/3) := by omega
  simp only [Zstd.seqHeader,seqIntro,guard,if_neg fits,first,bind,pure,
    Option.bind_some,if_neg (fail _)]
  cases Zstd.seqCount input head <;> rfl

def sequenceBytes (xs : List Byte) : ByteArray := ⟨(xs.map UInt8.ofBitVec).toArray⟩

private theorem sequenceBytes.drop (xs : List Byte) (i : Nat) :
    (sequenceBytes xs).extract i (sequenceBytes xs).size = sequenceBytes (xs.drop i) := by
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  change (xs.map UInt8.ofBitVec).toArray.extract i (xs.map UInt8.ofBitVec).toArray.size = _
  rw [← List.toArray_drop,← List.map_drop]
  rfl

private theorem sequenceBytes.one (xs : List Byte) (i : Nat) :
    Zstd.le (sequenceBytes xs) i 1 = xs[i]?.map (·.toNat) := by
  have len : (sequenceBytes xs).size = xs.length := by simp [sequenceBytes,ByteArray.size]
  rw [Zstd.le,guard,len]
  by_cases ok : i < xs.length
  · rw [if_pos (by omega),List.getElem?_eq_getElem ok]
    have mem : i < (sequenceBytes xs).size := by omega
    have val : Zstd.byteAt (sequenceBytes xs) i = xs[i].toNat := by
      rw [Zstd.byteAt,getElem?_pos _ i mem]
      simp [sequenceBytes,ByteArray.getElem_eq_getElem_data]
    simp [Zstd.little,val]
  rw [if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

private theorem sequenceBytes.two (head lo hi : Byte) (tail : List Byte) :
    Zstd.le (sequenceBytes (head::lo::hi::tail)) 1 2 = some (hi.toNat*256 + lo.toNat) := by
  let xs := sequenceBytes (head::lo::hi::tail)
  have size : 3 ≤ xs.size := by simp [xs,sequenceBytes,ByteArray.size]
  change Zstd.le xs 1 2 = _
  rw [Zstd.le,guard,if_pos size]
  have lower : Zstd.byteAt xs 1 = lo.toNat := by
    rw [Zstd.byteAt,getElem?_pos _ 1 (by omega)]
    rfl
  have upper : Zstd.byteAt xs 2 = hi.toNat := by
    rw [Zstd.byteAt,getElem?_pos _ 2 (by omega)]
    rfl
  simp [Zstd.little,lower,upper,Nat.mul_comm,Nat.add_comm]

open Classical in
private theorem sequenceModes (room count : Nat) (pre tail : List Byte) :
    let input := sequenceBytes (pre ++ tail)
    (do guard (0 < count ∧ count ≤ room/3)
        let modes ← Zstd.le input pre.length 1
        guard (modes%4 = 0)
        return (count,modes,input.extract (pre.length+1) input.size)) =
      if Block.badModes room count tail then none else
        tail[0]?.map fun mode => (count,mode.toNat,sequenceBytes (tail.drop 1)) := by
  dsimp only
  rw [sequenceBytes.one,List.getElem?_append_right (by omega),Nat.sub_self,
    sequenceBytes.drop,← List.drop_drop,List.drop_left]
  by_cases ok : 0 < count ∧ count ≤ room/3
  · rw [guard,if_pos ok]
    cases tail with
    | nil => simp [Block.badModes]
    | cons b bs =>
      simp [Block.badModes,guard,show count ≠ 0 by omega,show ¬room/3 < count by omega]
      split <;> rfl
  have bad : Block.badModes room count tail := by
    cases tail with
    | nil => exact trivial
    | cons b bs => unfold Block.badModes; omega
  rw [guard,if_neg ok,if_pos bad]
  rfl

open Classical in
theorem sequencePrefix (room : Nat) (head : Byte) (tail : List Byte) :
    let input := sequenceBytes (head::tail)
    seqIntro input room =
      if Block.badSequence room head tail then none else
        tail[Block.directExtra head]?.map fun mode =>
          (Block.directCount head tail,mode.toNat,Block.directTail head tail) := by
  dsimp only [seqIntro]
  rw [sequenceBytes.one]
  simp only [List.getElem?_cons_zero,Option.map_some,bind,Option.bind_some]
  unfold Zstd.seqCount Block.badSequence Block.directCount Block.directTail Block.directExtra
  by_cases short : head.toNat < 128
  · simp only [if_pos short]
    exact sequenceModes room head.toNat [head] tail
  simp only [if_neg short]
  by_cases wide : head.toNat = 255
  · simp only [if_pos wide]
    match tail with
    | [] | [_] =>
      simp [Zstd.le,guard,sequenceBytes,ByteArray.size,failure]
    | lo::hi::rest =>
      rw [sequenceBytes.two]
      simp only [bind,Option.bind_some,← Nat.add_assoc]
      exact sequenceModes room (32512+hi.toNat*256+lo.toNat) [head,lo,hi] rest
  simp only [if_neg wide]
  rw [sequenceBytes.one]
  match tail with
  | [] => simp [bind,Option.bind_none]
  | lo::rest =>
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,bind,Option.bind_some]
    exact sequenceModes room ((head.toNat-128)*256+lo.toNat) [head,lo] rest

private theorem readInitial_eq (input : ByteArray) (modes count : Nat) :
    readSequenceStart input modes count = Block.readInitial sequenceTable modes input count := by
  simp only [readSequenceStart,Block.readInitial,Block.startStream,Block.firstStates,
    Zstd.three,bind,pure,Option.map_bind,Option.bind_assoc,Option.map_some,
    Option.bind_some,Function.comp_def]

open Classical in
private theorem directHeader_eq (literals limit : Nat) (head : Byte) (tail : List Byte)
    (many : head.toNat ≠ 0) :
    (Zstd.seqHeader Zstd.seqOps Zstd.bitRead (sequenceBytes (head::tail)) literals limit
      Zstd.initialSeq).map (Option.map projectSequence) =
      if Block.badSequence (limit-literals) head tail then none else
        tail[Block.directExtra head]?.bind fun mode =>
          (Block.readInitial sequenceTable mode.toNat (Block.directTail head tail)
            (Block.directCount head tail)).map some := by
  rw [seqHeader_parts _ _ _ head.toNat (by rw [sequenceBytes.one]; rfl) many,sequencePrefix]
  split
  · rfl
  simp only [Option.bind_map,Function.comp_def,readInitial_eq]

end

/-- At public decoder entry, compare the linked sequence header with
    seqHeader for the original input. Failure returns zero. Success
    reaches the sequence loop with the exact initial reference state. -/
theorem zstdDirectSequenceHeader {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {pc n tag : Nat} {f : RunForm} {head : Byte} {tail data : List Byte}
    (entry : Ready s v (ptr 6551)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : TablesStorage domain v m) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (many : head.toNat ≠ 0) :
    let body := f.header tag n ++ (data ++ head::tail)
    let decoded := if v 14 < body.length then none else
      (Zstd.seqHeader Zstd.seqOps Zstd.bitRead (sequenceBytes (head::tail)) n (v 14)
        Zstd.initialSeq).map (Option.map projectSequence)
    Link.ThroughFills text domain (DirectHeaderResult domain v m pc n decoded) s := by
  have run := zstdThroughHeader sequenceTable_agrees entry ram link h space plain fits payload many
  intro body
  dsimp only at run ⊢
  rw [directHeader_eq n (v 14) head tail many]
  by_cases large : v 14 < body.length
  · rw [if_pos large]
    rw [if_pos (Or.inl large)] at run
    exact run
  rw [if_neg large]
  by_cases bad : Block.badSequence (v 14-n) head tail
  · rw [if_pos bad]
    rw [if_pos (Or.inr bad)] at run
    exact run
  rw [if_neg bad]
  rw [if_neg (not_or.mpr ⟨large,bad⟩)] at run
  exact run

open Classical in
/-- Starting at the public decoder entry, reject precisely the failed
    request guards or reach the last-sequence branch with both lengths
    and the updated bit count. Later checks can still reject a request. -/
theorem zstdDirectFirstRequest {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {stream : Zstd.SeqStream} {pc n tag : Nat} {f : RunForm} {head : Byte} {tail data : List Byte}
    (entry : Ready s v (ptr 6551)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : TablesStorage domain v m) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (many : head.toNat ≠ 0)
    (body : (f.header tag n ++ (data ++ head::tail)).length ≤ v 14)
    (ok : Zstd.seqHeader Zstd.seqOps Zstd.bitRead (sequenceBytes (head::tail)) n (v 14)
      Zstd.initialSeq = some (some stream)) :
    ∃ l o d x y mb lb, Zstd.Sequence.FirstRequest stream l o d x y mb lb ∧
      if Zstd.Sequence.FirstRequest.Bad stream o x y mb lb n (v 14-n) then
        Zstd.seqStep Zstd.seqOps Zstd.bitRead stream.input stream.tables stream.states stream.left
          n (v 14-n) Zstd.initialSeq.recent (stream.count-1) = none ∧
        Link.ThroughFills text domain (DirectFailure domain v pc) s
      else
        Link.ThroughFills text domain
          (DirectRequest domain v m n (projectSequence stream) o.symbol x y mb lb) s := by
  obtain ⟨live,few,fit,l,o,d,x,y,mb,lb,r⟩ := Zstd.Sequence.first_request ok
  have run := zstdDirectSequenceHeader entry ram link h space plain fits payload many
  dsimp only at run
  rw [if_neg (Nat.not_lt.mpr body),ok,Option.map_some,Option.map_some] at run
  refine ⟨l,o,d,x,y,mb,lb,r,?_⟩
  have step := fun t (res : DirectHeaderResult domain v m pc n (some (some (projectSequence stream))) t) =>
    res.request h.toDirectEntry link space.above fit live few
      r.ll r.off r.ml r.lit r.mat r.mlBits r.llBits r.mlBase r.llBase
  split
  · next bad =>
    refine ⟨r.reject bad,?_⟩
    change (projectSequence stream).badRequest o.symbol x y mb lb n (v 14-n) at bad
    exact run.map fun t res => by simpa only [if_pos bad] using step t res
  next good =>
    change ¬(projectSequence stream).badRequest o.symbol x y mb lb n (v 14-n) at good
    exact run.map fun t res => by simpa only [if_neg good] using step t res

def projectCommand (cmd : Zstd.Command) : CommandView :=
  ⟨cmd.states.ll,cmd.states.of,cmd.states.ml,cmd.left,
    (cmd.recent.first,cmd.recent.second,cmd.recent.third),
    cmd.step.literals,cmd.step.length,cmd.step.distance⟩

/-- A failed sequence step returns zero. A valid command still needs
    a legal source for the match. The first command can only refer to
    the literal bytes it is about to emit. -/
def directCommandResult (domain : Nat → Prop) (v : Registers) (m : RAM) (pc n : Nat)
    (stream : Zstd.SeqStream) (decoded : Option Zstd.Command) : Cpu → Prop :=
  match decoded with
  | none => DirectFailure domain v pc
  | some cmd =>
    if cmd.step.literals < cmd.step.distance then DirectFailure domain v pc
    else DirectCopy domain v m n (projectSequence stream) (projectCommand cmd)

open Zstd.Sequence.FirstRequest in
private theorem commandView_eq (stream : Zstd.SeqStream) (l o d : Zstd.Entry) (x y mb lb : Nat) :
    projectCommand (command stream l o d x y mb lb) =
      Block.commandView (projectSequence stream) l o d x y mb lb := by
  simp only [projectCommand,command,nextStates,Block.commandView,Block.iterCommand,Block.nextLL,Block.nextOff,
    Block.nextML,projectSequence,nextLeft,Block.commandLeft,Block.afterFields]
  by_cases last : stream.count = 1 <;> simp only [last,↓reduceIte] <;> rfl

open Classical Zstd.Sequence.FirstRequest in
private theorem stepResult {domain : Nat → Prop} {v : Registers} {m : RAM} {pc n : Nat}
    {stream : Zstd.SeqStream} {l o d : Zstd.Entry} {x y mb lb : Nat} {s : Cpu}
    (h : DirectEntry domain v) (link : v 1 = address pc) (above : v 2 ≤ v 10)
    (fit : n ≤ v 14) (live : 0 < stream.count)
    (r : Zstd.Sequence.FirstRequest stream l o d x y mb lb)
    (good : ¬Bad stream o x y mb lb n (v 14-n))
    (res : DirectRequest domain v m n (projectSequence stream) o.symbol x y mb lb s) :
    directCommandResult domain v m pc n stream
      (Zstd.seqStep Zstd.seqOps Zstd.bitRead stream.input stream.tables stream.states stream.left
        n (v 14-n) Zstd.initialSeq.recent (stream.count-1)) s := by
  have lit := stream.tables.ll.entryBound l (Array.mem_of_getElem? r.ll)
  have ofs := stream.tables.of.entryBound o (Array.mem_of_getElem? r.off)
  have mat := stream.tables.ml.entryBound d (Array.mem_of_getElem? r.ml)
  have run := res.transition h link above r.ll r.off r.ml lit ofs mat r.widths.1 r.widths.2 good
  by_cases short : Truncated stream l o d x y
  · rw [r.rejectTransition live short]
    change (projectSequence stream).truncated l o d x y at short
    rw [if_pos short] at run
    exact run
  rw [r.step live good short]
  change ¬(projectSequence stream).truncated l o d x y at short
  rw [if_neg short] at run
  have minimum : 3 ≤ mb := of_decide_eq_true
    (List.all_eq_true.mp (show Zstd.Wire.mlBase.all (3 ≤ ·) = true by decide +kernel)
      mb (List.mem_of_getElem? r.mlBase))
  have guard := run.distance h link above fit minimum r.ll r.off r.ml lit ofs mat good
  dsimp only at guard
  rw [← commandView_eq] at guard
  let cmd := command stream l o d x y mb lb
  change (if cmd.step.distance = 0 ∨ cmd.step.literals < cmd.step.distance
    then DirectFailure domain v pc s
    else DirectCopy domain v m n (projectSequence stream) (projectCommand cmd) s) at guard
  by_cases zero : (history stream o x y lb).first = 0
  · rw [if_pos zero]
    rw [if_pos (.inl zero)] at guard
    exact guard
  rw [if_neg zero,directCommandResult]
  by_cases far : cmd.step.literals < cmd.step.distance
  · rw [if_pos far]
    rw [if_pos (.inr far)] at guard
    exact guard
  rw [if_neg far]
  have nonzero : cmd.step.distance ≠ 0 := zero
  rw [if_neg (not_or.mpr ⟨nonzero,far⟩)] at guard
  exact guard

/-- Compare the first complete sequence step with Sail at public entry.
    The successful postcondition stops before the first output byte. -/
theorem zstdDirectFirstCommand {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {stream : Zstd.SeqStream} {pc n tag : Nat} {f : RunForm} {head : Byte} {tail data : List Byte}
    (entry : Ready s v (ptr 6551)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : TablesStorage domain v m) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (many : head.toNat ≠ 0)
    (body : (f.header tag n ++ (data ++ head::tail)).length ≤ v 14)
    (ok : Zstd.seqHeader Zstd.seqOps Zstd.bitRead (sequenceBytes (head::tail)) n (v 14)
      Zstd.initialSeq = some (some stream)) :
    Link.ThroughFills text domain (directCommandResult domain v m pc n stream
      (Zstd.seqStep Zstd.seqOps Zstd.bitRead stream.input stream.tables stream.states stream.left
        n (v 14-n) Zstd.initialSeq.recent (stream.count-1))) s := by
  obtain ⟨l,o,d,x,y,mb,lb,r,path⟩ := zstdDirectFirstRequest entry ram link h space plain fits
    payload many body ok
  split at path
  · rw [path.1]
    exact path.2
  next good =>
    obtain ⟨live,_,fit,_⟩ := Zstd.Sequence.first_request ok
    exact path.map fun _ res => stepResult h.toDirectEntry link space.above fit live r good res

def directOutputResult (domain : Nat → Prop) (v : Registers) (m : RAM) (pc n : Nat)
    (stream : Zstd.SeqStream) (f : RunForm) (tag : Nat) (data : List Byte)
    (decoded : Option Zstd.Command) : Cpu → Prop :=
  match decoded with
  | none => DirectFailure domain v pc
  | some cmd =>
    if cmd.step.literals < cmd.step.distance then DirectFailure domain v pc
    else if stream.count = 1 then fun s =>
      Block.CopyBounds n (v 14) (projectCommand cmd) ∧
        CommandReturn domain v pc n data tag (projectCommand cmd) s
    else DirectAdvanced domain v m n (projectSequence stream) (projectCommand cmd) f tag data

/-- Compare the first sequence step through output. A one-command stream
    returns to the caller, including any trailing raw or repeated literals.
    A longer stream reaches the next iteration with the first bytes checked. -/
theorem zstdDirectFirstOutput {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {stream : Zstd.SeqStream} {pc n tag : Nat} {f : RunForm} {head : Byte} {tail data : List Byte}
    (entry : Ready s v (ptr 6551)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : TablesStorage domain v m) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (many : head.toNat ≠ 0)
    (buffers : ResidentBuffers v)
    (body : (f.header tag n ++ (data ++ head::tail)).length ≤ v 14)
    (ok : Zstd.seqHeader Zstd.seqOps Zstd.bitRead (sequenceBytes (head::tail)) n (v 14)
      Zstd.initialSeq = some (some stream)) :
    Link.ThroughMemory text domain (directOutputResult domain v m pc n stream f tag data
      (Zstd.seqStep Zstd.seqOps Zstd.bitRead stream.input stream.tables stream.states stream.left
        n (v 14-n) Zstd.initialSeq.recent (stream.count-1))) s := by
  have run := zstdDirectFirstCommand entry ram link h space plain fits payload many body ok
  cases decoded : Zstd.seqStep Zstd.seqOps Zstd.bitRead stream.input stream.tables stream.states
      stream.left n (v 14-n) Zstd.initialSeq.recent (stream.count-1) with
  | none =>
    rw [decoded] at run
    exact run.memory
  | some cmd =>
    rw [decoded,directCommandResult] at run
    rw [directOutputResult]
    by_cases far : cmd.step.literals < cmd.step.distance
    · rw [if_pos far] at run ⊢
      exact run.memory
    rw [if_neg far] at run ⊢
    have path := run.memory.bind fun _ pre =>
      pre.execute h plain fits payload buffers.endPtr (buffers.apart h payload)
    split
    · next last =>
      apply path.bind
      intro t back
      have bounds : Block.CopyBounds n (v 14) (projectCommand cmd) := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,valid,_⟩ := back
        exact valid
      exact (back.finish h link space.above plain fits payload buffers last).map fun _ res =>
        ⟨bounds,res⟩
    exact path

end ZstdOp

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
