import RegScript.RVProofs
import RegScript.CSource.Witness.Tests
import RegScript.Zstd.Header.Table
import RegScript.Zstd.Sequence.Wire
import RegScript.Zstd.Sequence.Coded
import RegScript.ZstdABI
import RegScript.ZstdFseState
import RegScript.ZstdSequences
import RegScript.ZstdLiterals
import RegScript.ZstdNativeEntropy
import ReleaseImage
import Libc.Paged

/-! Load the standalone Sail checks with the Lake verifier modules first.
Compare the imported C control guard and Zstd FSE reader with the linked
image. Check all four public Zstd entry points from their first instruction
through return, including malformed inputs and linked memory routines.
Only page visitors can interrupt those runs. The paged proofs account
for each visitor snapshot on success and the planner's last-use table. -/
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
        Link.AtPC text domain back n ZstdPC.buildFse (buildRegs z ZstdPC.readFse) (committedInput z b)

/-- Compare the actual linked read_fse instructions with the parsed
    C declaration and the wire reader for any legal input span. The
    memset continuation ranges over every ABI-compliant host return.
    The result specifies the call to build_fse, including its expected
    table, without assuming that its machine instructions produce it. -/
theorem read_fse_to_builder (h : ReaderInput domain w m)
    (hit : Link.AtPC text domain s fuel ZstdPC.readFse w m) (link : w 1 = address pc)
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
    (hit : Link.AtPC text domain s fuel ZstdPC.readFse w m) (link : w 1 = address pc)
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
    (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM w m))
    (h : Input domain w) (link : w 1 = address pc) (call : FirstTable w m t ZstdPC.block)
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
    (hit : Link.AtPC text domain s 240 ZstdPC.table t (Block.tableRAM u (frameRAM v a))) :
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
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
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

private theorem sequenceBytes.slice (pre xs tail : List Byte) :
    Zstd.slice (sequenceBytes (pre ++ (xs ++ tail))) pre.length xs.length =
      some (sequenceBytes xs) := by
  let input := sequenceBytes (pre ++ (xs ++ tail))
  have bound : pre.length+xs.length ≤ input.size := by simp [input,sequenceBytes,ByteArray.size]
  have read : input.extract pre.length (pre.length+xs.length) = sequenceBytes xs := by
    apply ByteArray.ext
    rw [ByteArray.data_extract,← Array.toList_inj, Array.toList_extract]
    simp only [input,sequenceBytes,List.toList_toArray,List.extract_eq_take_drop,
      ← List.map_drop,← List.map_take,List.drop_left,Nat.add_sub_cancel_left,List.take_left]
  rw [Zstd.slice,guard,if_pos bound,read]
  rfl

private theorem sequenceBytes.size (xs : List Byte) : (sequenceBytes xs).size = xs.length :=
  by simp [sequenceBytes,ByteArray.size]

private theorem sequenceBytes.runHeader (f : RunForm) (tag n : Nat) (tail : List Byte)
    (plain : tag ≤ 1) (fits : n < f.capacity) :
    let input := sequenceBytes (f.header tag n ++ tail)
    ∃ first value, Zstd.le input 0 1 = some first ∧ first%4 = tag ∧
      (if first/4%4%2 = 0 then 1 else (first/4%4+3)/2) = f.width ∧
      Zstd.le input 0 f.width = some value ∧ value/(if f.width = 1 then 8 else 16) = n := by
  dsimp only
  cases f
  · change n < 32 at fits
    refine ⟨(8*n+tag)%256,(8*n+tag)%256,?_,by omega,?_,?_,?_⟩
    · rw [sequenceBytes.one]; rfl
    · change (if _ then _ else _) = 1
      split <;> omega
    · rw [RunForm.width,sequenceBytes.one]; rfl
    simp only [RunForm.width,if_true]
    omega
  · change n < 4096 at fits
    refine ⟨(16*n+4+tag)%256,(16*n+4+tag)%256+256*(n/16%256),?_,by omega,?_,?_,?_⟩
    · rw [sequenceBytes.one]; rfl
    · rw [show (16*n+4+tag)%256/4%4 = 1 by omega]
      rfl
    · simp [RunForm.header,RunForm.width,Zstd.le,guard,Zstd.little,Zstd.byteAt,
        sequenceBytes.size,ByteArray.getElem_eq_getElem_data]
      rfl
    change _ / 16 = n
    omega
  change n < 1048576 at fits
  refine ⟨(16*n+12+tag)%256,(16*n+12+tag)%256+256*(n/16%256+256*(n/4096%256)),
    ?_,by omega,?_,?_,?_⟩
  · rw [sequenceBytes.one]; rfl
  · rw [show (16*n+12+tag)%256/4%4 = 3 by omega]
    rfl
  · simp [RunForm.header,RunForm.width,Zstd.le,guard,Zstd.little,Zstd.byteAt,
      sequenceBytes.size,ByteArray.getElem_eq_getElem_data]
    rfl
  change _ / 16 = n
  omega

/-- Every fitting raw or repeated header, including a wider header and
    an empty run, yields its declared bytes and the exact sequence tail. -/
theorem RunForm.wireReadLiterals (f : RunForm) {tag n limit : Nat} {data tail : List Byte}
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (room : n ≤ limit) :
    ∃ lit : ByteArray, lit.size = n ∧
      (∀ i, i < n → lit.data[i]? = data[if tag = 0 then i else 0]?.map UInt8.ofBitVec) ∧
      Zstd.wireReadLiterals Zstd.bitRead (sequenceBytes (f.header tag n ++ (data ++ tail)))
        limit none = some (lit,none,sequenceBytes tail) := by
  obtain ⟨first,value,start,kind,width,word,count⟩ :=
    sequenceBytes.runHeader f tag n (data ++ tail) plain fits
  have rest := sequenceBytes.drop (f.header tag n ++ (data ++ tail)) (f.width + data.length)
  rw [← f.headerLength tag n,← List.drop_drop,List.drop_left,List.drop_left,
    f.headerLength] at rest
  simp only [Zstd.wireReadLiterals,Zstd.readLiteralsWith,start,bind,Option.bind_some,
    kind,if_pos plain,width,word,count,guard,if_pos room,pure]
  by_cases raw : tag = 0
  · rw [if_pos raw] at payload
    have slice := sequenceBytes.slice (f.header tag n) data tail
    rw [f.headerLength,payload] at slice
    rw [payload] at rest
    refine ⟨sequenceBytes data,(sequenceBytes.size data).trans payload,?_,?_⟩
    · intro i _
      simp only [sequenceBytes,if_pos raw,List.getElem?_toArray,List.getElem?_map]
    rw [if_pos raw,slice,rest]
    rfl
  rw [if_neg raw] at payload
  rw [payload] at rest
  have inside : 0 < data.length := by omega
  let b := UInt8.ofBitVec data[0]
  have source : (sequenceBytes (f.header tag n ++ (data ++ tail)))[f.width]? = some b := by
    have valid : f.width < (sequenceBytes (f.header tag n ++ (data ++ tail))).size := by
      rw [sequenceBytes.size,List.length_append,List.length_append,f.headerLength]
      omega
    rw [getElem?_pos (sequenceBytes (f.header tag n ++ (data ++ tail))) f.width valid,
      ByteArray.getElem_eq_getElem_data]
    simp only [sequenceBytes,List.getElem_toArray,List.getElem_map,
      List.getElem_append_right (Nat.le_of_eq (f.headerLength tag n)),f.headerLength,
      Nat.sub_self,List.getElem_append_left inside]
    rfl
  refine ⟨⟨Array.replicate n b⟩,by simp [ByteArray.size],?_,?_⟩
  · intro i hi
    simp only [Array.getElem?_replicate,if_pos hi,if_neg raw,List.getElem?_eq_getElem inside,
      Option.map_some,b]
  rw [if_neg raw,source,rest]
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
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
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
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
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
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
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
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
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

noncomputable section

/-! ## Resident execution from the sequence header to the public return -/

private def distances (recent : Zstd.Recent) := (recent.first,recent.second,recent.third)

private def literalPtr (v : Registers) (f : RunForm) (tag used : Nat) :=
  literalSource v f + if tag = 0 then used else 0

private def PrefixBytes (v : Registers) (z : RAM) (out : Zstd.Bytes) :=
  ∀ i, i < out.size → out[i]? = some (z (v 13 + i))

variable {domain : Nat → Prop} {s : Cpu} {v w u t b : Registers} {m a z : RAM}
  {stream : Zstd.SeqStream} {recent : Zstd.Recent} {lit out : Zstd.Bytes}
  {f : RunForm} {pc n tag used room fuel spill : Nat} {data tail : List Byte}

private def IterReady (domain : Nat → Prop) (v u : Registers) (before z : RAM)
    (stream : Zstd.SeqStream) (out : Zstd.Bytes) (src tag n room : Nat)
    (cmd : CommandView) (s : Cpu) : Prop :=
  let q := projectSequence stream
  ∃ fuel r A, Block.CopyRegs u r (v 10) room n (q.count-1) cmd out.size ∧
    RestartSlots domain v u before A (cmd.next q) cmd.history src tag n out.size ∧
    Block.CommandKept v u z A ∧ PrefixBytes v A out ∧
    Link.AtPC text domain s fuel (ZstdPC.block+1214) r A

private def iterResult (domain : Nat → Prop) (v u : Registers) (before z : RAM)
    (stream : Zstd.SeqStream) (out : Zstd.Bytes) (src tag n room pc : Nat)
    (step : Option Zstd.Command) (s : Cpu) : Prop :=
  match step with
  | none => DirectFailure domain v pc s
  | some cmd =>
    if out.size+cmd.step.literals < cmd.step.distance then DirectFailure domain v pc s
    else IterReady domain v u before z stream out src tag n room (projectCommand cmd) s

open Zstd.Sequence.FirstRequest in
private theorem iterCommand_eq (stream : Zstd.SeqStream) (recent : Zstd.Recent)
    (l o d : Zstd.Entry) (x y mb lb : Nat) :
    projectCommand (command stream l o d x y mb lb recent) =
      Block.iterCommand (projectSequence stream) (distances recent) l o d x y mb lb := by
  simp only [projectCommand,command,nextStates,Block.iterCommand,Block.nextLL,Block.nextOff,
    Block.nextML,projectSequence,nextLeft,Block.commandLeft,Block.afterFields]
  by_cases last : stream.count = 1 <;> simp only [last,↓reduceIte] <;> rfl

open Classical Zstd.Sequence.FirstRequest in
private theorem iterStep {src : Nat} {initial : RAM}
    (ctx : LoopFrame domain v m w u a)
    (h : DirectEntry domain v) (above : v 2 ≤ v 13) (link : v 1 = address pc)
    (region : Block.Region domain u initial (v 10))
    (valid : stream.tables.Valid) (indices : stream.states.InRange stream.tables)
    (bounds : (projectSequence stream).Bounds) (size : stream.input.size ≤ 131072)
    (live : 0 < stream.count) (count : stream.count ≤ 131072)
    (fit : out.size+n+room ≤ v 14) (positive : 0 < recent.first)
    (regs : Block.LoopRegs u b (v 10) room (projectSequence stream))
    (mem : RestartSlots domain v u (frameRAM v a) z (projectSequence stream) (distances recent)
      src tag n out.size spill)
    (bytes : PrefixBytes v z out)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+958) b z) :
    iterResult domain v u (frameRAM v a) z stream out src tag n room pc
      (Zstd.seqStep Zstd.seqOps Zstd.bitRead stream.input stream.tables stream.states stream.left
        n room recent (stream.count-1)) s := by
  obtain ⟨l,o,d,x,y,mb,lb,r⟩ := Zstd.Sequence.request (s := stream) valid indices
  have ll := stream.tables.ll.entryBound l (Array.mem_of_getElem? r.ll)
  have off := stream.tables.of.entryBound o (Array.mem_of_getElem? r.off)
  have ml := stream.tables.ml.entryBound d (Array.mem_of_getElem? r.ml)
  have path := zstdIterate hit ctx h link region regs mem bounds size live count fit
    r.ll r.off r.ml r.lit r.mat r.mlBits r.llBits r.mlBase r.llBase ll off ml
  by_cases bad : Bad stream o x y mb lb n room
  · rw [r.reject bad]
    rw [if_pos (.inl bad)] at path
    exact path
  rw [r.outcome live bad recent]
  by_cases short : Truncated stream l o d x y
  · rw [if_pos short]
    rw [if_pos (.inr short)] at path
    exact path
  rw [if_neg short]
  change ¬(projectSequence stream).badRequest o.symbol x y mb lb n room at bad
  change ¬(projectSequence stream).truncated l o d x y at short
  rw [if_neg (not_or.mpr ⟨bad,short⟩)] at path
  obtain ⟨k,p,j,extra,keep,bits,hit⟩ := path
  have guard := ctx.iterDistance h link region mem bounds size fit positive r.ll r.off r.ml
    ll off ml bad extra keep bits hit
  dsimp only at guard
  rw [← iterCommand_eq] at guard
  let cmd := command stream l o d x y mb lb recent
  by_cases zero : (history stream o x y lb recent).first = 0
  · rw [if_pos zero]
    rw [if_pos (.inl zero)] at guard
    exact guard
  rw [if_neg zero,iterResult]
  by_cases far : out.size+cmd.step.literals < cmd.step.distance
  · rw [if_pos far]
    rw [if_pos (.inr far)] at guard
    exact guard
  rw [if_neg far]
  have nonzero : (projectCommand cmd).distance ≠ 0 := zero
  change ¬out.size+(projectCommand cmd).literals < (projectCommand cmd).distance at far
  rw [if_neg (not_or.mpr ⟨nonzero,far⟩)] at guard
  obtain ⟨steps,r,A,ready,slots,away,done⟩ := guard
  refine ⟨steps,r,A,ready,slots,away,?_,done⟩
  intro i hi
  rw [away.above _ (by omega)]
  exact bytes i hi

private def PayloadBytes (lit : Zstd.Bytes) (data : List Byte) (tag : Nat) :=
  ∀ i, i < lit.size → lit[i]? = data[if tag = 0 then i else 0]?.map UInt8.ofBitVec

private theorem payloadRead {i : Nat} (bytes : PayloadBytes lit data tag)
    (source : ∀ j b, data[j]? = some b → (z (literalSource v f + j)).toNat = b.toNat)
    (payload : data.length = if tag = 0 then lit.size else 1)
    (hi : used + i < lit.size) :
    lit[used + i]? = some (z (literalPtr v f tag used + if tag = 0 then i else 0)) := by
  have ok : (if tag = 0 then used + i else 0) < data.length := by
    rw [payload]
    split <;> omega
  rw [bytes _ hi,List.getElem?_eq_getElem ok,Option.map_some,literalPtr,Nat.add_assoc]
  have add : (if tag = 0 then used else 0)+(if tag = 0 then i else 0) =
      (if tag = 0 then used + i else 0) := by split <;> rfl
  rw [add]
  congr 1
  apply UInt8.toNat_inj.mp
  exact (source _ _ (List.getElem?_eq_getElem ok)).symm

private theorem prefixCopy {cmd : CommandView} {made : Zstd.Bytes} {final : RAM}
    (bytes : PrefixBytes v z out) (litBytes : PayloadBytes lit data tag)
    (source : ∀ j b, data[j]? = some b → (z (literalSource v f + j)).toNat = b.toNat)
    (payload : data.length = if tag = 0 then lit.size else 1)
    (width : made.size = out.size+cmd.size) (fits : used+cmd.literals ≤ lit.size)
    (positive : 0 < cmd.distance) (backed : cmd.distance ≤ out.size+cmd.literals)
    (wire : ∀ i, i < out.size+cmd.size → made[i]? =
      (out ++ lit.extract used (used+cmd.literals))[Block.iterIndex out.size cmd i]?)
    (machine : ∀ i, i < out.size+cmd.size →
      let p := Block.iterIndex out.size cmd i
      final (v 13 + i) = if p < out.size then z (v 13 + p)
        else z (literalPtr v f tag used + if tag = 0 then p-out.size else 0)) :
    PrefixBytes v final made := by
  intro i hi
  rw [width] at hi
  let j := Block.iterIndex out.size cmd i
  have bound : j < out.size+cmd.literals := by
    have := Nat.mod_lt (i-(out.size+cmd.literals)) positive
    unfold j Block.iterIndex
    split <;> omega
  rw [wire i hi,machine i hi]
  change (out ++ lit.extract used (used+cmd.literals))[j]? = some (if j < out.size then _
    else _)
  by_cases early : j < out.size
  · rw [if_pos early,Array.getElem?_append_left early,bytes _ early]
  rw [if_neg early,Array.getElem?_append_right (by omega),Array.getElem?_extract]
  split
  · exact payloadRead litBytes source payload (by omega)
  omega

private theorem endLoop {q : SequenceStart} {hist : Nat × Nat × Nat}
    (ctx : DirectFirst domain v m w u t a)
    (h : LiteralEntry domain v m (f.header tag lit.size ++ (data ++ tail)))
    (link : v 1 = address pc) (buffers : ResidentBuffers v)
    (region : Block.Region domain u (frameRAM v a) (v 10))
    (plain : tag ≤ 1) (fits : lit.size < f.capacity)
    (payload : data.length = if tag = 0 then lit.size else 1)
    (litBytes : PayloadBytes lit data tag)
    (done : used ≤ lit.size) (fit : out.size+(lit.size-used) ≤ v 14)
    (regs : Block.LoopRegs u b (v 10) room q)
    (mem : RestartSlots domain v u (frameRAM v a) z q hist (literalPtr v f tag used)
      tag (lit.size-used) out.size spill)
    (bytes : PrefixBytes v z out)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1480) b z) :
    Link.ThroughMemory text domain (residentResult domain v pc
      (if q.left = 0 ∧ out.size+(lit.size-used) = v 14
       then some (out ++ lit.extract used lit.size) else none)) s := by
  by_cases empty : used = lit.size
  · have noneLeft := mem.remaining
    rw [empty,Nat.sub_self] at noneLeft
    obtain ⟨k,r,A,kept,result,same,back⟩ := ctx.finishCommand h.toDirectEntry link region
      regs.toFixed mem.saved regs.frame regs.out regs.bits noneLeft mem.out.position hit
    rw [empty,Nat.sub_self,Nat.add_zero,show lit.extract lit.size lit.size = #[] by simp,Array.append_empty]
    apply Link.ThroughMemory.done
    split
    · next yes =>
      rw [if_pos yes] at result
      refine ⟨k,r,A,kept,result,yes.2,?_,back⟩
      intro i hi
      rw [same _ (by have := h.outputAbove; omega)]
      exact bytes i hi
    next no =>
      rw [if_neg no] at result
      exact ⟨k,r,A,kept,result,back⟩
  have trail := mem.trailing h plain payload buffers (by omega) fit
  apply (ctx.finishTrailing h.toDirectEntry link region regs.toFixed mem.saved regs.frame
    regs.out regs.bits trail hit).map
  rintro t ⟨k,r,A,kept,result,same,copy,back⟩
  split
  · next yes =>
    rw [if_pos yes] at result
    have width : (out ++ lit.extract used lit.size).size = v 14 := by
      rw [Array.size_append,Array.size_extract]
      omega
    refine ⟨k,r,A,kept,result,width,?_,back⟩
    intro i hi
    have := h.outputAbove
    by_cases old : i < out.size
    · rw [Array.getElem?_append_left old,same _ (by omega) (.inl (by omega)),bytes i old]
    rw [Array.getElem?_append_right (by omega),Array.getElem?_extract]
    split
    · rw [show v 13 + i = v 13+out.size+(i-out.size) by omega,copy yes.1 _ (by omega)]
      exact payloadRead litBytes (mem.payload ctx h plain fits) payload (by omega)
    omega
  next no =>
    rw [if_neg no] at result
    exact ⟨k,r,A,kept,result,back⟩

private theorem runResident {input : ByteArray} {tables : Zstd.Tables}
    {states : Zstd.States} {left count : Nat}
    (ctx : DirectFirst domain v m w u t a)
    (h : LiteralEntry domain v m (f.header tag lit.size ++ (data ++ tail)))
    (link : v 1 = address pc) (buffers : ResidentBuffers v) (work : v 2 ≤ v 10)
    (region : Block.Region domain u (frameRAM v a) (v 10))
    (plain : tag ≤ 1) (fits : lit.size < f.capacity)
    (payload : data.length = if tag = 0 then lit.size else 1)
    (litBytes : PayloadBytes lit data tag)
    (valid : tables.Valid) (size : input.size ≤ 131072)
    (indices : states.InRange tables) (bits : left ≤ 8 * input.size) (few : count ≤ 131072)
    (done : used ≤ lit.size) (fit : out.size+(lit.size-used)+room ≤ v 14)
    (positive : 0 < recent.first)
    (regs : Block.LoopRegs u b (v 10) room (projectSequence ⟨input,tables,states,left,count⟩))
    (mem : RestartSlots domain v u (frameRAM v a) z (projectSequence ⟨input,tables,states,left,count⟩)
      (distances recent) (literalPtr v f tag used) tag (lit.size-used) out.size spill)
    (bytes : PrefixBytes v z out)
    (hit : Link.AtPC text domain s fuel (Block.iterExit count) b z) :
    Link.ThroughMemory text domain (residentResult domain v pc
      (Zstd.Sequence.residentLoop (v 14) input tables states left lit used out room recent count)) s := by
  induction count generalizing states left used out room recent s fuel b z spill with
  | zero =>
    have result := endLoop ctx h link buffers region plain fits payload litBytes done (by omega)
      regs mem bytes hit
    rw [Zstd.Sequence.residentLoop]
    change Link.ThroughMemory text domain (residentResult domain v pc
      (if left = 0 ∧ out.size+(lit.size-used) = v 14 then some (out ++ lit.extract used lit.size)
       else none)) s at result
    split at result
    · next ok =>
      simp only [guard,if_pos ok,bind,pure,Option.bind_some]
      exact result
    next bad =>
      simp only [guard,if_neg bad,bind,failure,Option.bind_none]
      exact result
  | succ k ih =>
    let stream : Zstd.SeqStream := ⟨input,tables,states,left,k+1⟩
    have bounds : (projectSequence stream).Bounds := ⟨indices.1,indices.2.1,indices.2.2,bits⟩
    have act := iterStep (stream := stream) ctx.loopFrame h.toDirectEntry h.outputAbove link region valid
      indices bounds size (Nat.succ_pos _) few fit positive regs mem bytes hit
    change iterResult domain v u (frameRAM v a) z stream out (literalPtr v f tag used) tag
      (lit.size-used) room pc
      (Zstd.seqStep Zstd.seqOps Zstd.bitRead input tables states left (lit.size-used) room recent k)
      s at act
    rw [Zstd.Sequence.residentLoop]
    cases step : Zstd.seqStep Zstd.seqOps Zstd.bitRead input tables states left (lit.size-used)
        room recent k with
    | none =>
      rw [step] at act
      exact .done act
    | some cmd =>
      rw [step,iterResult] at act
      have it := Zstd.Sequence.iteration valid indices step
      have := it.literals
      have := it.length
      let start := out ++ lit.extract used (used+cmd.step.literals)
      have width : start.size = out.size+cmd.step.literals := by
        unfold start
        rw [Array.size_append,Array.size_extract]
        omega
      simp only [bind,Option.bind_some]
      by_cases far : out.size+cmd.step.literals < cmd.step.distance
      · rw [if_pos far] at act
        have bad : ¬Zstd.guarded none start cmd.step.distance cmd.step.length :=
          fun impossible => by have := impossible.2.1; omega
        have rejected : Zstd.wireCopy none start cmd.step.distance cmd.step.length = none := by
          simp [Zstd.wireCopy,guard,bad]
        rw [rejected]
        exact .done act
      rw [if_neg far] at act
      obtain ⟨steps,r,A,copyRegs,slots,_,prior,go⟩ := act
      obtain ⟨made,write,len,wire⟩ :=
        Zstd.Sequence.resident_copy start cmd.step.distance cmd.step.length it.positive (by omega)
      rw [write,Option.bind_some]
      rw [width] at len wire
      rw [Nat.add_assoc] at len
      have machine := ctx.iterCopy (q := projectSequence stream) h plain fits payload buffers done
        fit it.literals it.minimum it.length it.positive (Nat.le_of_not_lt far) copyRegs slots go
      have src := slots.payload ctx h plain fits
      apply machine.bind
      intro back copied
      have roomOK : out.size+(projectCommand cmd).size ≤ v 14 := by
        change out.size+(cmd.step.literals+cmd.step.length) ≤ v 14
        omega
      obtain ⟨k',j,final,again,newSlots,output,next⟩ := copied.advance ctx h.toDirectEntry
        work h.dataAbove h.outputAbove buffers region it.positive roomOK it.length
        (by omega) copyRegs slots
      have outputBytes := prefixCopy (cmd := projectCommand cmd) prior litBytes src payload len
        (by change used+cmd.step.literals ≤ _; omega) it.positive (Nat.le_of_not_lt far)
        (by rw [Nat.add_assoc] at wire; exact wire) output
      have slotPtr : (literalSource v f + if tag = 0 then used else 0)+(if tag = 0 then (projectCommand cmd).literals else 0) =
          literalPtr v f tag (used+cmd.step.literals) := by
        unfold literalPtr
        split <;> simp [projectCommand,Nat.add_assoc]
      have usedEq : lit.size-used-(projectCommand cmd).literals = lit.size-(used+cmd.step.literals) :=
        Nat.sub_sub _ _ _
      rw [slotPtr,usedEq,← show made.size = out.size+(projectCommand cmd).size from len] at newSlots
      exact ih it.states (Nat.le_trans it.left bits) (by omega) (by omega)
        (by omega) (by rw [← it.distance]; exact it.positive) again newSlots outputBytes next

def residentWire (size : Nat) (body : List Byte) : Option Zstd.Bytes :=
  if body.length ≤ size then
    (Zstd.runBlocks Zstd.wire none size (sequenceBytes body) {} #[] size 1).map Zstd.Result.output
  else none

private theorem residentNonzero {head : Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (many : head.toNat ≠ 0) (room : n ≤ v 14) :
    Link.ThroughMemory text domain (residentResult domain v pc
      (residentWire (v 14) (f.header tag n ++ (data ++ head::tail)))) s := by
  have run := zstdDirectSequenceHeader entry ram link h space plain fits payload many
  dsimp only at run
  unfold residentWire
  split
  · next admitted =>
    rw [if_neg (Nat.not_lt_of_le admitted)] at run
    obtain ⟨literals,size,bytes,read⟩ := f.wireReadLiterals (tail := head::tail) plain fits payload room
    subst n
    cases header : Zstd.seqHeader Zstd.seqOps Zstd.bitRead (sequenceBytes (head::tail))
        literals.size (v 14) Zstd.initialSeq with
    | none =>
      rw [header] at run
      rw [Zstd.Sequence.wire_reject read header]
      exact run.memory
    | some opt =>
      cases opt with
      | none =>
        rw [header] at run
        exact run.memory.bind fun _ absurd => False.elim absurd
      | some st =>
        rw [header,Option.map_some,Option.map_some] at run
        rw [Zstd.Sequence.wire_resident read header]
        obtain ⟨live,few,fit,_⟩ := Zstd.Sequence.first_request header
        obtain ⟨valid,indices⟩ := Zstd.Sequence.header_valid Zstd.initial_valid
          (by rwa [Zstd.wordRead_eq]) (input := sequenceBytes (head::tail)) (litCount := literals.size)
          (limit := v 14) (s := st)
        have := h.small
        apply run.memory.bind
        intro back ready
        obtain ⟨w,u,t,a,k,b,z,spill,ctx,region,bounds,limit,regs,slots,hit⟩ :=
          ready.startLoop h space.above plain fits
        have zero : literalPtr v f tag 0 = literalSource v f := by simp [literalPtr]
        rw [← zero] at slots
        have pcLoop : Block.iterExit st.count = ZstdPC.block+958 := by
          rw [Block.iterExit,if_neg (by omega)]
        rw [← pcLoop] at hit
        exact runResident (lit := literals.data) (out := #[]) (used := 0) ctx h link
          buffers space.above region plain fits payload bytes valid limit indices bounds.remaining
          (by omega) (by omega) (by simp; omega) (by decide) regs slots (by simp [PrefixBytes]) hit
  next big =>
    rw [if_pos (Nat.lt_of_not_le big)] at run
    exact run.memory

end

noncomputable section

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {f : RunForm} {pc n tag : Nat} {data tail : List Byte}

/-- Reject before the first sequence when the declared run is too long,
    input ends in the payload or before the count, or a zero count is
    followed by more bytes. -/
theorem zstdDirectBadPayload {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {pc n tag : Nat} {f : RunForm} {rest : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ rest))
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (bad : v 14 < n ∨ rest.length ≤ (if tag = 0 then n else 1) ∨
      ∃ data tail, rest = data ++ 0::tail ∧ data.length = (if tag = 0 then n else 1) ∧
        tail ≠ []) :
    Link.ThroughFills text domain (DirectFailure domain v pc) s := by
  let body := f.header tag n ++ rest
  have prefixEq : prefixResult (v 11) (sizeField (v 14) ++ body) =
      if body.length ≤ v 14 then v 14 else 0 := by
    have := h.space
    have := h.dataAbove
    have := f.bounds
    exact (sizeField.shape h.small).result h.small (by omega)
      (by rw [List.length_append,RunForm.headerLength]; omega)
  by_cases admitted : body.length ≤ v 14
  case neg =>
    rw [if_neg admitted] at prefixEq
    have invalid : prefixResult (v 11) (sizeField (v 14) ++ body) ≠ v 14 := by
      rw [prefixEq]; exact Ne.symm h.size
    apply (zstdMismatch entry ram link h.toDirectEntry h.source invalid).map
    rintro back ⟨_,r,_,kept,status,done⟩
    exact ⟨_,r,_,kept,status,done⟩
  rw [if_pos admitted] at prefixEq
  apply (zstdToBlock entry ram h.toDirectEntry h.source prefixEq).map
  rintro back ⟨w,u,args,frame,call,hit⟩
  have layout := h.layout w (Nat.le_trans admitted h.small)
  obtain ⟨input,bytes⟩ := Block.LiteralInput.fromCall h layout frame call hit
  obtain ⟨kind,width,count⟩ := Block.headerAt plain fits bytes
  have raw := Nat.le_trans (Nat.le_of_eq kind) plain
  have fail : Block.Rejected domain back 138 (ZstdPC.decode+119) u
      (frameRAM v (parsed v w m (sizeField (v 14) ++ body))) := by
    by_cases enough : n ≤ u 14
    case neg => exact Block.zstdBlockOverrun hit input call.link raw (.inl (by rw [count]; omega))
    have used : Block.used u (frameRAM v (parsed v w m (sizeField (v 14) ++ body))) =
        f.width+(if tag = 0 then n else 1) := by
      rw [Block.used,Block.cost,kind,width,count]
    have len := call.len.trans layout.len
    rw [List.length_append,RunForm.headerLength] at len
    rcases bad with large | short | ⟨data,tail,parts,payload,extra⟩
    · have := call.limit
      omega
    · exact Block.zstdBlockOverrun hit input call.link raw (.inr (by rw [used]; omega))
    rw [parts,List.length_append,List.length_cons] at len
    rw [← payload] at used
    have more := List.length_pos_iff.mpr extra
    have last : Block.sequenceByte u (frameRAM v (parsed v w m (sizeField (v 14) ++ body))) = 0 := by
      rw [Block.sequenceByte,used,readLE,bytes (f.width+data.length) 0 (by
        rw [parts,← f.headerLength tag n,List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left,List.getElem?_append_right (by omega),Nat.sub_self]
        rfl)]
      rfl
    have stop := Block.zstdBlockNoSequences hit input call.link raw (by omega) (by rw [used]; omega) last
    rw [if_pos (.inl (by rw [used]; omega))] at stop
    exact stop
  obtain ⟨r,z,same,status,done⟩ := Block.rejectedDirect h.toDirectEntry link args frame call fail
  exact ⟨_,r,z,same,status,done⟩

private theorem WithCopy.memory {domain : Nat → Prop} {s : Cpu} {dst src n : Nat}
    {post : Cpu → Prop} (run : WithCopy domain dst src n post s) :
    Link.ThroughMemory text domain post s := by
  cases run with
  | done _ result => exact .done result
  | call _ hit abi dest data len apart _ resume =>
    refine .copy hit ⟨abi,?_⟩ ?_
    · rw [dest,data,len]
      exact apart.symm
    intro back t ready ram same
    rw [dest,data,len] at ram
    exact .done (resume back t ready ram same)

/-- A zero sequence marker must terminate the body. A raw run cannot
    fill the declared output and also fit both headers into its size.
    A repeated run succeeds exactly at the declared output size. -/
theorem zstdDirectZero {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {pc n tag : Nat} {f : RunForm} {tail data : List Byte} {lit : Zstd.Bytes}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ 0::tail)))
    (space : ResidentBuffers v) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (size : lit.size = n)
    (bytes : ∀ i, i < n → lit[i]? = data[if tag = 0 then i else 0]?.map UInt8.ofBitVec) :
    let body := f.header tag n ++ (data ++ 0::tail)
    Link.ThroughMemory text domain (residentResult domain v pc
      (if tail = [] ∧ n = v 14 ∧ body.length ≤ v 14 then some lit else none)) s := by
  dsimp only
  by_cases empty : tail = []
  case neg =>
    rw [if_neg (fun ok => empty ok.1)]
    exact (zstdDirectBadPayload entry ram link h plain fits
      (.inr (.inr ⟨data,tail,rfl,payload,empty⟩))).memory
  subst tail
  by_cases raw : tag = 0
  · subst tag
    rw [if_pos rfl] at payload
    clear size bytes
    subst n
    have apart : 1 < (rawLiterals (v 14) f data).length →
        rawStart v f+data.length ≤ v 13 ∨ v 13+data.length ≤ rawStart v f := by
      intro copied
      have spans := space.apart h rfl rfl
      change literalSource v f+data.length ≤ v 13 ∨ v 13+data.length ≤ literalSource v f
      unfold rawLiterals at copied
      split at copied
      · omega
      simp at copied
    rw [if_neg (by simp only [List.length_append,RunForm.headerLength,List.length_cons,
      List.length_nil]; omega)]
    apply (zstdRawVerdict (f := f) (xs := data) entry ram link h fits apart).memory.bind
    intro back copy
    apply copy.memory.map
    rintro ret ⟨r,z,kept,status,_,done⟩
    exact ⟨_,r,z,kept,status,done⟩
  have repeatTag : tag = 1 := by omega
  subst tag
  rw [if_neg (by decide : (1 : Nat) ≠ 0)] at payload
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp payload
  have rep : RepeatEntry domain v m f n b := ⟨h,fits⟩
  change Link.ThroughMemory text domain (residentResult domain v pc
    (if [] = ([] : List Byte) ∧ n = v 14 ∧ (f.payload n b).length ≤ v 14
      then some lit else none)) s
  rw [RunForm.payloadLength]
  split
  · next ok =>
    apply (zstdRepeatResult entry ram link rep ok.2.2 (by omega) (by omega)).memory.map
    rintro back ⟨r,z,kept,status,written,done⟩
    rw [decide_eq_true ok.2.1] at status
    refine ⟨_,r,z,kept,status,by omega,?_,done⟩
    intro i hi
    rw [bytes i (by omega),if_neg (by decide : (1 : Nat) ≠ 0)]
    exact congrArg some (UInt8.toNat_inj.mp (written i (by omega)).symm)
  next bad =>
    apply (zstdRepeatVerdict entry ram link rep).memory.map
    rintro back ⟨r,z,kept,status,done⟩
    rw [decide_eq_false (fun ok => bad ⟨rfl,ok.2,ok.1⟩)] at status
    exact ⟨_,r,z,kept,status,done⟩

private theorem wire_zero (tail : List Byte) (input : ByteArray)
    (lit : ByteArray) (window : Nat)
    (read : Zstd.wireReadLiterals Zstd.bitRead input window none =
      some (lit,none,sequenceBytes (0::tail))) (room : lit.size ≤ window) (pos : 0 < window) :
    (Zstd.runBlocks Zstd.wire none window input {} #[] window 1).map Zstd.Result.output =
      if tail = [] ∧ lit.size = window then some lit.data else none := by
  have start := sequenceBytes.one (0::tail) 0
  change Zstd.le (sequenceBytes (0::tail)) 0 1 = some 0 at start
  by_cases ok : tail = [] ∧ 0 < lit.size
  · have header : Zstd.seqHeader Zstd.seqOps Zstd.bitRead (sequenceBytes (0::tail)) lit.size
        window Zstd.initialSeq = some none := by
      simp only [Zstd.seqHeader,guard,if_pos room,bind,Option.bind_some,start]
      simp [sequenceBytes.size,ok.1,ok.2]
    rw [Zstd.Sequence.wire_empty read header]
    simp [ok.1]
  have header : Zstd.seqHeader Zstd.seqOps Zstd.bitRead (sequenceBytes (0::tail)) lit.size
      window Zstd.initialSeq = none := by
    have bad : ¬((sequenceBytes (0::tail)).size = 1 ∧ 0 < lit.size) := by
      simpa [sequenceBytes.size] using ok
    simp only [Zstd.seqHeader,guard,if_pos room,bind,Option.bind_some,start,if_neg bad]
    rfl
  have no : ¬(tail = [] ∧ lit.size = window) := fun eq => ok ⟨eq.1,by omega⟩
  rw [Zstd.Sequence.wire_reject read header,if_neg no]
  rfl

private theorem residentWithCount {head : Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1) (room : n ≤ v 14) :
    Link.ThroughMemory text domain (residentResult domain v pc
      (residentWire (v 14) (f.header tag n ++ (data ++ head::tail)))) s := by
  by_cases many : head.toNat ≠ 0
  · exact residentNonzero entry ram link h space buffers plain fits payload many room
  have eq : head = 0 := BitVec.eq_of_toNat_eq (by simpa using many)
  subst head
  obtain ⟨lit,size,bytes,read⟩ := f.wireReadLiterals (tail := 0::tail) plain fits payload room
  have run := zstdDirectZero entry ram link h buffers plain fits payload (lit := lit.data) size bytes
  dsimp only at run
  rw [residentWire,wire_zero tail _ lit _ read (by omega) (Nat.pos_of_ne_zero h.size),size]
  split
  · next small => simpa only [small,and_true] using run
  next large => simpa only [iff_false_intro large,and_false,if_false] using run

private theorem wire_no_literals {body : List Byte} {window : Nat}
    (bad : Zstd.wireReadLiterals Zstd.bitRead (sequenceBytes body) window none = none) :
    residentWire window body = none := by
  have whole (input : ByteArray) : Zstd.slice input 0 input.size = some input := by
    simp [Zstd.slice,guard,ByteArray.extract_zero_size]
  simp [residentWire,Zstd.runBlocks,Zstd.wire,Zstd.readBlock,whole,bad]

private theorem wire_bad_payload {rest : List Byte} {window : Nat}
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (bad : window < n ∨ rest.length ≤ (if tag = 0 then n else 1)) :
    residentWire window (f.header tag n ++ rest) = none := by
  by_cases exactSize : rest.length = (if tag = 0 then n else 1) ∧ n ≤ window
  · obtain ⟨lit,_,_,read⟩ := f.wireReadLiterals (tail := []) plain fits exactSize.1 exactSize.2
    rw [List.append_nil] at read
    have fail : Zstd.seqHeader Zstd.seqOps Zstd.bitRead (sequenceBytes []) lit.size window
        Zstd.initialSeq = none := by
      simp [Zstd.seqHeader,guard,sequenceBytes.one]
    rw [residentWire,Zstd.Sequence.wire_reject read fail]
    split <;> rfl
  apply wire_no_literals
  obtain ⟨first,value,start,kind,width,word,count⟩ :=
    sequenceBytes.runHeader f tag n rest plain fits
  simp only [Zstd.wireReadLiterals,Zstd.readLiteralsWith,start,bind,Option.bind_some,
    kind,if_pos plain,width,word,count,guard,pure]
  by_cases room : n ≤ window
  · rw [if_pos room,Option.bind_some]
    have size : (sequenceBytes (f.header tag n ++ rest)).size = f.width+rest.length := by
      rw [sequenceBytes.size,List.length_append,f.headerLength]
    by_cases raw : tag = 0
    · rw [if_pos raw] at bad exactSize ⊢
      rw [Zstd.slice,guard,if_neg (by omega)]
      rfl
    rw [if_neg raw] at bad exactSize ⊢
    rw [getElem?_neg _ _ (by omega)]
    rfl
  rw [if_neg room]
  rfl

theorem zstdResidentRun {rest : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ rest))
    (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (plain : tag ≤ 1) (fits : n < f.capacity) :
    Link.ThroughMemory text domain (residentResult domain v pc
      (residentWire (v 14) (f.header tag n ++ rest))) s := by
  by_cases bad : v 14 < n ∨ rest.length ≤ (if tag = 0 then n else 1)
  · rw [wire_bad_payload plain fits bad]
    exact (zstdDirectBadPayload entry ram link h plain fits (Or.imp_right Or.inl bad)).memory
  let size := if tag = 0 then n else 1
  have enough : size < rest.length := Nat.lt_of_not_ge (not_or.mp bad).2
  have splitRest := List.take_append_drop size rest
  have length : (rest.take size).length = size := by rw [List.length_take]; omega
  have has : 0 < (rest.drop size).length := by rw [List.length_drop]; omega
  obtain ⟨head,tail,eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos has)
  rw [eq] at splitRest
  have room := Nat.le_of_not_lt (not_or.mp bad).1
  let data := rest.take size
  change data ++ head::tail = rest at splitRest
  rw [← splitRest] at h ⊢
  exact residentWithCount entry ram link h space buffers plain fits length room

end

noncomputable section

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {f : RunForm} {pc n tag : Nat} {data tail : List Byte}

private theorem plainWidth_wire (x : Nat) :
    Block.plainWidth x = if x / 4 % 4 % 2 = 0 then 1 else (x / 4 % 4 + 3) / 2 := by
  have mask : x &&& 4 = x%8 &&& 4 := by
    rw [show x &&& 4 = x &&& ((2^3-1) &&& 4) from rfl,
      ← Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod]
  have low : x%8 &&& 4 = 0 ↔ x%8/4 = 0 :=
    (show ∀ i : Fin 8, i.val &&& 4 = 0 ↔ i.val/4 = 0 by decide +kernel)
      ⟨_, Nat.mod_lt _ (by decide)⟩
  simp only [Block.plainWidth,Block.format,mask,low,show x%8/4 = x/4%4%2 by omega]

theorem partitionPlain (first : Byte) (tail : List Byte) (plain : first.toNat%4 ≤ 1) :
    (∃ f : RunForm, ∃ tag n rest, tag ≤ 1 ∧ n < f.capacity ∧
      first::tail = f.header tag n ++ rest) ∨
    (first::tail).length < Block.plainWidth first.toNat := by
  by_cases short : (first::tail).length < Block.plainWidth first.toNat
  · exact .inr short
  rw [plainWidth_wire,List.length_cons] at short
  have cap := first.isLt
  by_cases one : first.toNat/4%4%2 = 0
  · refine .inl ⟨.one,_,first.toNat/8,tail,plain,?_,?_⟩
    · change _ < 32; omega
    simp only [RunForm.header,List.cons_append,List.nil_append,List.cons.injEq,and_true]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega
  rw [if_neg one] at short
  cases tail with
  | nil => simp only [List.length_nil] at short; omega
  | cons second tail =>
    have cap2 := second.isLt
    by_cases two : first.toNat/4%4 = 1
    · refine .inl ⟨.two,_,first.toNat/16 + 16*second.toNat,tail,plain,?_,?_⟩
      · change _ < 4096; omega
      simp only [RunForm.header,List.cons_append,List.nil_append,List.cons.injEq,and_true]
      constructor <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega
    cases tail with
    | nil => simp only [List.length_cons,List.length_nil] at short; omega
    | cons third tail =>
      have cap3 := third.isLt
      refine .inl ⟨.three,_,first.toNat/16+16*second.toNat+4096*third.toNat,tail,plain,?_,?_⟩
      · change _ < 1048576; omega
      simp only [RunForm.header,List.cons_append,List.nil_append,List.cons.injEq,and_true]
      refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega

private theorem firstLiteralByte (first : Byte) (tail : List Byte) :
    Zstd.le (sequenceBytes (first::tail)) 0 1 = some first.toNat := by
  let input := sequenceBytes (first::tail)
  have size : input.size = (first::tail).length := by simp [input,sequenceBytes,ByteArray.size]
  have live : 0 < input.size := by rw [size,List.length_cons]; omega
  have value : Zstd.byteAt input 0 = first.toNat := by
    rw [Zstd.byteAt,getElem?_pos _ 0 live]
    rfl
  change Zstd.le input 0 1 = some first.toNat
  rw [Zstd.le,guard,if_pos (by omega)]
  simp [Zstd.little,value]

theorem wireNoTree (first : Byte) (tail : List Byte) (window : Nat) (reuse : first.toNat%4 = 3) :
    Zstd.wireReadLiterals Zstd.bitRead (sequenceBytes (first::tail)) window none = none := by
  simp only [Zstd.wireReadLiterals,Zstd.readLiteralsWith,firstLiteralByte,bind,Option.bind_some,
    reuse,if_neg (by decide : ¬ 3 ≤ 1),if_neg (by decide : ¬ 3 = 2),Option.map_none,Option.bind_none]
  simp [guard]

theorem wireShort (first : Byte) (tail : List Byte) (window : Nat) (plain : first.toNat%4 ≤ 1)
    (short : (first::tail).length < Block.plainWidth first.toNat) :
    Zstd.wireReadLiterals Zstd.bitRead (sequenceBytes (first::tail)) window none = none := by
  let input := sequenceBytes (first::tail)
  have size : input.size = (first::tail).length := by simp [input,sequenceBytes,ByteArray.size]
  have head : Zstd.le input 0 1 = some first.toNat := firstLiteralByte first tail
  have fail : Zstd.le input 0 (Block.plainWidth first.toNat) = none := by
    rw [Zstd.le,guard,if_neg (by omega)]
    rfl
  change Zstd.wireReadLiterals Zstd.bitRead input window none = none
  simp only [Zstd.wireReadLiterals,Zstd.readLiteralsWith,head,bind,Option.bind_some,
    if_pos plain,← plainWidth_wire,fail,Option.bind_none]

private theorem truncatedReturn {first : Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (first::tail))
    (short : (first::tail).length < Block.headerBytes first.toNat) :
    Link.ThroughFills text domain (DirectFailure domain v pc) s := by
  apply (zstdInspectBody entry ram link h).map
  intro back result
  split at result
  case isFalse => exact result
  obtain ⟨w,u,a,k,ctx,hit⟩ := result
  apply ctx.truncated hit h.toDirectEntry link
  rw [ctx.first,ctx.call.len,ctx.layout.len]
  exact short

theorem zstdResidentPlain {first : Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (first::tail))
    (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (plain : first.toNat%4 ≤ 1) :
    Link.ThroughMemory text domain (residentResult domain v pc
      (residentWire (v 14) (first::tail))) s := by
  rcases partitionPlain first tail plain with ⟨f,tag,n,rest,kind,size,body⟩ | short
  · rw [body] at h ⊢
    exact zstdResidentRun entry ram link h space buffers kind size
  rw [wire_no_literals (wireShort first tail _ plain short)]
  have narrow : (first::tail).length < Block.headerBytes first.toNat := by
    rw [Block.headerBytes,Block.kind,if_neg (Nat.not_lt_of_ge plain)]
    exact short
  exact (truncatedReturn entry ram link h narrow).memory

variable {cap : Nat} {body : List Byte}

open Zstd.Native in
private theorem admitResident (positive : 0 < cap) (small : cap ≤ 131072)
    (nonempty : 0 < body.length) :
    Zstd.admit (sizeField cap ++ body) 4000000 =
      if body.length ≤ cap then some ⟨cap,[],body⟩ else none := by
  have field := sizeField.shape small
  rw [← readPrefix_eq,readPrefix]
  by_cases fits : (sizeField cap ++ body).length < maximum
  case neg =>
    have := field.length
    rw [List.length_append] at fits
    change ¬(sizeField cap).length + body.length < 4000000 at fits
    rw [if_neg (by omega),guard,if_neg (by rw [List.length_append]; exact fits)]
    rfl
  have bits : RestrictedC.prefixProgram.tapeBits cap Zstd.Native.slots page = 0 := by
    change (if 131072 < cap then _ else 0) = _
    rw [if_neg (by omega)]
  have bound : cap ≤ maximum := by change cap ≤ 4000000; omega
  have flat : cap ≤ Zstd.Native.slots * page := small
  rw [guard,if_pos fits,field.parse]
  change finishPrefix cap body = _
  simp [finishPrefix,bits,bound,flat,Nat.ne_of_gt positive,RestrictedC.PrefixProgram.tapeBytes,
    show RestrictedC.prefixProgram.byteBits = 8 by rfl,guard,Nat.ne_of_gt nonempty]
  split <;> rfl

/-- For a nonempty resident body the public ABI checks the prefix and
    runs exactly one wire block. A successful block already certifies
    the output length checked by the entry point. -/
theorem residentABI_body (positive : 0 < cap) (small : cap ≤ 131072)
    (nonempty : 0 < body.length) :
    Zstd.Native.residentABI (some (sizeField cap ++ body)) true true cap =
      if body.length ≤ cap then
        ((Zstd.runBlocks Zstd.wire none cap (sequenceBytes body) {} #[] cap 1).map
          Zstd.Result.output).map Array.toList
      else none := by
  have admitted := admitResident positive small nonempty
  rw [Zstd.Native.residentABI_eq,Zstd.Native.specification]
  split
  · next fits =>
    rw [if_pos fits] at admitted
    have payload : Zstd.payload Zstd.wire ⟨cap,[],body⟩ =
        Zstd.runBlocks Zstd.wire none cap (sequenceBytes body) {} #[] cap 1 := by
      simp only [Zstd.payload,ZstdBounds.blockLimit,if_pos small]
      rfl
    rw [← payload]
    cases parsed : Zstd.payload Zstd.wire ⟨cap,[],body⟩ with
    | none => simp [guard,small,admitted,parsed]
    | some r =>
      have size : r.output.size = cap :=
        (Zstd.payload_complete admitted (by rw [Zstd.executable_eq]; exact parsed)).1
      simp [guard,small,admitted,parsed,size]
  next large =>
    rw [if_neg large] at admitted
    simp [guard,small,admitted]


end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w u : Registers} {m a : RAM}
  {body tail : List Byte} {first : Byte}

theorem CodedFrame.wireLE (ctx : CodedFrame domain v m w u a body) (n : Nat)
    (enough : n ≤ u 12) :
    Zstd.le (sequenceBytes body) 0 n = some (readLE (frameRAM v a) n (u 11)) := by
  have len := ctx.call.len.trans ctx.layout.len
  have bytes (i : Nat) (inside : i < body.length) :
      Zstd.byteAt (sequenceBytes body) i = (frameRAM v a (u 11 + i)).toNat := by
    rw [ctx.bytes i body[i] (List.getElem?_eq_getElem inside)]
    have within : i < (sequenceBytes body).size := by simpa [sequenceBytes,ByteArray.size] using inside
    rw [Zstd.byteAt,getElem?_pos _ i within]
    simp [sequenceBytes,ByteArray.getElem_eq_getElem_data]
  have little (k i : Nat) (inside : i+k ≤ body.length) :
      Zstd.little (sequenceBytes body) i k = readLE (frameRAM v a) k (u 11 + i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [Zstd.little,readLE,bytes i (by omega),ih _ (by omega),Nat.add_assoc]
  have size : (sequenceBytes body).size = body.length := by simp [sequenceBytes,ByteArray.size]
  rw [Zstd.le,guard,if_pos (by omega),little n 0 (by omega)]
  rfl

private theorem sequenceBytes.payload (xs : List Byte) (offset n : Nat)
    (bound : offset+n ≤ xs.length) :
    Zstd.slice (sequenceBytes xs) offset n =
      some (sequenceBytes ((xs.drop offset).take n)) := by
  have size : (sequenceBytes xs).size = xs.length := by simp [sequenceBytes,ByteArray.size]
  rw [Zstd.slice,guard,if_pos (by omega)]
  refine congrArg some ?_
  apply ByteArray.ext
  rw [ByteArray.data_extract,← Array.toList_inj,Array.toList_extract]
  simp only [sequenceBytes,List.toList_toArray,List.extract_eq_take_drop,
    ← List.map_drop,← List.map_take,Nat.add_sub_cancel_left]

def codedLiterals (format count : Nat) (payload rest : List Byte) :
    Option (ByteArray × Option Zstd.Huffman × ByteArray) := do
  let (tree, stream) ← Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (sequenceBytes payload)
  let literals ← Zstd.decodeHuffman Zstd.prepareTable (Zstd.decodeStream Zstd.scalar)
    tree stream count (format != 0)
  return (literals,some tree,sequenceBytes rest)

theorem CodedFrame.wireHeader (ctx : CodedFrame domain v m w u a (first::tail))
    (kind : first.toNat%4 = 2) :
    let ram := frameRAM v a
    let width := Block.codedWidth (Block.byte u ram)
    let count := Block.decodedSize u ram
    let size := Block.encodedSize u ram
    Zstd.wireReadLiterals Zstd.bitRead (sequenceBytes (first::tail)) (v 14) none =
      if u 12 < width then none
      else if count = 0 ∨ u 14 < count ∨ Block.codedLeft u ram < size then none
      else codedLiterals (Block.format (Block.byte u ram)) count
        (((first::tail).drop width).take size) ((first::tail).drop (width+size)) := by
  intro ram width count size
  have len := ctx.call.len.trans ctx.layout.len
  have total : (sequenceBytes (first::tail)).size = u 12 := by
    simp [len,sequenceBytes,ByteArray.size]
  have head : Zstd.le (sequenceBytes (first::tail)) 0 1 = some (Block.byte u ram) :=
    ctx.wireLE 1 (by rw [len]; simp)
  have mode : Block.byte u ram % 4 = 2 := ctx.first ▸ kind
  rw [← Zstd.readLiterals_eq,Zstd.readLiterals,Zstd.buildFse_eq,Zstd.decodeStream_eq]
  simp only [Zstd.readLiteralsWith,bind,head,Option.bind_some,mode,
    if_neg (show ¬(2 ≤ 1) by decide),ite_true]
  change ((Zstd.le (sequenceBytes (first::tail)) 0 width).bind _) = _
  by_cases short : u 12 < width
  · have fail : Zstd.le (sequenceBytes (first::tail)) 0 width = none := by
      rw [Zstd.le,guard,if_neg (by omega)]; rfl
    rw [fail,if_pos short]; rfl
  rw [if_neg short,ctx.wireLE width (by omega),Option.bind_some]
  change ((guard (0 < count ∧ count ≤ v 14) : Option Unit).bind _) = _
  have limit := ctx.call.limit
  have left : Block.codedLeft u ram = u 12-width := rfl
  by_cases bad : count = 0 ∨ u 14 < count
  · rw [if_pos (by omega : count = 0 ∨ u 14 < count ∨ Block.codedLeft u ram < size)]
    rw [guard,if_neg (show ¬(0 < count ∧ count ≤ v 14) by omega)]
    rfl
  rw [guard,if_pos (show 0 < count ∧ count ≤ v 14 by omega)]
  change ((Zstd.slice (sequenceBytes (first::tail)) width size).bind _) = _
  by_cases truncated : Block.codedLeft u ram < size
  · have fail : Zstd.slice (sequenceBytes (first::tail)) width size = none := by
      rw [Zstd.slice,guard,if_neg (by omega)]; rfl
    rw [if_pos (show count = 0 ∨ u 14 < count ∨ Block.codedLeft u ram < size from
      .inr (.inr truncated)),fail]
    rfl
  rw [if_neg (by omega : ¬(count = 0 ∨ u 14 < count ∨ Block.codedLeft u ram < size)),
    sequenceBytes.payload (first::tail) width size (by omega),Option.bind_some,
    sequenceBytes.drop]
  rfl

/-- The cursor stores in compressed_block leave both slices in place. -/
theorem CodedFrame.wirePayload (ctx : CodedFrame domain v m w u a body)
    (enough : Block.codedWidth (Block.byte u (frameRAM v a)) ≤ u 12)
    (available : Block.encodedSize u (frameRAM v a) ≤ Block.codedLeft u (frameRAM v a)) :
    let ram := frameRAM v a
    let width := Block.codedWidth (Block.byte u ram)
    let size := Block.encodedSize u ram
    let payload := (body.drop width).take size
    let rest := body.drop (width+size)
    payload.length = size ∧ rest.length = Block.codedLeft u ram-size ∧
      (∀ i, i < size → (Block.codedRAM u ram (Block.codedData u ram + i)).toNat =
        Zstd.byteAt (sequenceBytes payload) i) ∧
      (∀ i, i < rest.length → (Block.codedRAM u ram (Block.codedData u ram+size + i)).toNat =
        Zstd.byteAt (sequenceBytes rest) i) := by
  intro ram width size payload rest
  have len := ctx.call.len.trans ctx.layout.len
  have room : size ≤ u 12-width := available
  have whole : width ≤ u 12 := enough
  have part : payload.length = size := by
    unfold payload
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have left : rest.length = Block.codedLeft u ram-size := by
    change (body.drop (width+size)).length = u 12-width-size
    rw [List.length_drop]; omega
  have byte (xs : List Byte) (i : Nat) (hi : i < xs.length) :
      Zstd.byteAt (sequenceBytes xs) i = xs[i].toNat := by
    have inside : i < (sequenceBytes xs).size := by simpa [sequenceBytes,ByteArray.size] using hi
    rw [Zstd.byteAt,getElem?_pos _ i inside]
    simp [sequenceBytes,ByteArray.getElem_eq_getElem_data]
  have source (i : Nat) (hi : i < body.length) :
      (Block.codedRAM u ram (u 11 + i)).toNat = body[i].toNat := by
    have := ctx.input.apart
    rw [(Block.codedRAM.scratch _ _).outside ctx.input.space _ (by omega)]
    exact ctx.bytes i body[i] (List.getElem?_eq_getElem hi)
  have base : Block.codedData u ram = u 11+width := rfl
  refine ⟨part,left,?_,?_⟩
  · intro i hi
    rw [base,Nat.add_assoc,source _ (by omega),byte payload i (by omega)]
    simp only [payload,List.getElem_take,List.getElem_drop]
  intro i hi
  have : rest.length = body.length-(width+size) := List.length_drop
  rw [base,Nat.add_assoc (u 11) width size,Nat.add_assoc,source _ (by omega),byte rest i hi]
  simp only [rest,List.getElem_drop]

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def weightSpan (header : Nat) := if header < 128 then header else (header-127+1)/2

def packedValues (n : Nat) (bytes : List Byte) :=
  (List.range n).map fun i =>
    let pair := Zstd.byteAt (sequenceBytes bytes) (i/2)
    if i%2 = 0 then pair/16 else pair%16

def wireWeights (header : Nat) (bytes : List Byte) :=
  let payload := bytes.take (weightSpan header)
  if header < 128 then Zstd.readWeights Zstd.wireBuildFse Zstd.bitRead (sequenceBytes payload)
  else some (packedValues (header-127) payload)

theorem wireTreeEmpty : Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead
    (sequenceBytes []) = none := by
  have short : Zstd.le (sequenceBytes []) 0 1 = none := by
    rw [Zstd.le,guard,if_neg (by decide)]
    rfl
  simp only [Zstd.readHuffman,short,bind,Option.bind_none]

variable {b : Byte} {bytes : List Byte}

theorem wireTreeShort (short : bytes.length < weightSpan b.toNat) :
    Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (sequenceBytes (b::bytes)) = none := by
  have fail : Zstd.slice (sequenceBytes (b::bytes)) 1 (weightSpan b.toNat) = none := by
    have size : (sequenceBytes (b::bytes)).size = bytes.length+1 := by
      simp [sequenceBytes,ByteArray.size]
    rw [Zstd.slice,guard,if_neg (by omega)]
    rfl
  simp only [Zstd.readHuffman,firstLiteralByte,bind,Option.bind_some,← weightSpan.eq_def,fail,
    Option.bind_none]

private theorem badHistogram {α : Type} (ws : List Nat) (bad : ¬ Block.Histogram.valid ws)
    (next : Unit → Option α) :
    (guard (ws.all (· ≤ 11)) : Option Unit).bind (fun _ =>
      (guard (0 < (ws.map Zstd.weightSize).sum ∧ (ws.map Zstd.weightSize).sum < 2048) :
        Option Unit).bind next) = none := by
  rw [guard]
  split
  · next ok =>
    have bounds : ¬(0 < (ws.map Zstd.weightSize).sum ∧ (ws.map Zstd.weightSize).sum < 2048) :=
      fun h => bad ⟨ok,h⟩
    simp [guard,bounds]
  rfl

theorem wireTreeRejected (enough : weightSpan b.toNat ≤ bytes.length)
    (bad : ∀ ws, wireWeights b.toNat bytes = some ws → ¬ Block.Histogram.valid ws) :
    Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (sequenceBytes (b::bytes)) = none := by
  have slice := sequenceBytes.payload (b::bytes) 1 (weightSpan b.toNat) (by simp; omega)
  rw [List.drop_succ_cons,List.drop_zero] at slice
  simp only [Zstd.readHuffman,firstLiteralByte,bind,Option.bind_some,← weightSpan.eq_def,slice]
  unfold wireWeights at bad
  split
  · next low =>
    rw [if_pos low] at bad
    cases eq : Zstd.readWeights Zstd.wireBuildFse Zstd.bitRead
        (sequenceBytes (bytes.take (weightSpan b.toNat))) with
    | none => rfl
    | some ws =>
      exact badHistogram ws (bad ws eq) _
  next high =>
    rw [if_neg high] at bad
    let ws := packedValues (b.toNat-127) (bytes.take (weightSpan b.toNat))
    exact badHistogram ws (bad ws rfl) _

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Block

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {a : RAM} {fuel : Nat}
  {initial : Array Nat}

theorem weightInput.eq {payload : List Byte} (len : payload.length = t 21)
    (bytes : ∀ i, i < t 21 → (a (t 22 + i)).toNat = Zstd.byteAt (sequenceBytes payload) i) :
    weightInput t a = sequenceBytes payload := by
  have size : (weightInput t a).size = (sequenceBytes payload).size := by
    rw [weightInput.size]; simp [sequenceBytes,ByteArray.size,len]
  apply ByteArray.ext
  apply Array.ext size
  intro i hi _
  have ok : i < (weightInput t a).size := hi
  have ok' : i < (sequenceBytes payload).size := size ▸ ok
  have read := bytes i (by rw [← weightInput.size t a]; exact ok)
  rw [← weightInput.byte t a i ok,Zstd.byteAt,Zstd.byteAt,
    getElem?_pos (weightInput t a) i ok,getElem?_pos (sequenceBytes payload) i ok'] at read
  exact UInt8.toNat_inj.mp read

def weightStart (input : ByteArray) : Option (Zstd.Table × ByteArray × Nat) := do
  let (table,rest) ← Zstd.wireReadFse Zstd.bitRead input 6 12
  let left ← Zstd.startBits rest
  guard (2*table.log ≤ left)
  return (table,rest,left)

/-- Each initial state consumes one field of width table.log.
    The linked guard checks those two widths together. -/
theorem weightStart.readWeights (input : ByteArray) :
    Zstd.readWeights Zstd.wireBuildFse Zstd.bitRead input =
      (weightStart input).bind fun (table,rest,left) =>
        Zstd.weightsLoop Zstd.bitRead rest table (left-2*table.log)
          (Zstd.bitRead rest (left-table.log) table.log)
          (Zstd.bitRead rest (left-2*table.log) table.log) 254 := by
  rw [Zstd.readWeights,weightStart,← Zstd.wireReadFse]
  cases Zstd.wireReadFse Zstd.bitRead input 6 12 with
  | none => rfl
  | some pair =>
    obtain ⟨table,rest⟩ := pair
    simp only [bind,Option.bind_some]
    cases Zstd.startBits rest with
    | none => rfl
    | some left =>
      by_cases fits : 2*table.log ≤ left
      · simp only [Zstd.field,guard,if_pos fits,if_pos (show table.log ≤ left by omega),
          if_pos (show table.log ≤ left-table.log by omega),bind,pure,Option.bind_some,
          Nat.sub_sub,← Nat.two_mul]
      by_cases first : table.log ≤ left
      · simp only [Zstd.field,guard,if_neg fits,if_pos first,
          if_neg (show ¬ table.log ≤ left-table.log by omega),bind,pure,Option.bind_some]
        rfl
      simp only [Zstd.field,guard,if_neg fits,if_neg first,bind,Option.bind_some]
      rfl

def WeightStartReturn (domain : Nat → Prop) (w t : Registers) (a : RAM)
    (decoded : Option (Zstd.Table × ByteArray × Nat)) (s : Cpu) : Prop :=
  ∃ k v b, WeightKept w t a v b ∧
    match decoded with
    | none => Link.AtPC text domain s k (ZstdPC.block+502) v b
    | some (table,rest,left) =>
      WeightTable w t a b table rest ∧ table.Valid 12 6 ∧
      Zstd.startBits rest = some left ∧ 2*table.log ≤ left ∧
      v 10 = t 22+t 21-rest.size ∧ v 13 = left ∧ v 14 = 2*table.log ∧
      v 16 = table.log ∧ v 12 = left%8 ∧
      Link.AtPC text domain s k (ZstdPC.block+519) v b

private theorem badWeightMarker {rest : ByteArray}
    (bad : rest.size = 0 ∨ Zstd.byteAt rest (rest.size-1) = 0) :
    Zstd.startBits rest = none := by
  by_cases empty : rest.size = 0
  · rw [Zstd.startBits,getElem?_neg rest (rest.size-1) (by omega)]
    rfl
  have inside : rest.size-1 < rest.size := by omega
  have zero := bad.resolve_left empty
  rw [Zstd.byteAt,getElem?_pos rest (rest.size-1) inside] at zero
  have byte : rest[rest.size-1] = 0 := UInt8.toNat_inj.mp zero
  simp [Zstd.startBits,getElem?_pos rest (rest.size-1) inside,guard,byte]

theorem WeightReturn.start {input : ByteArray}
    (run : WeightReturn domain w t a (Zstd.wireReadFse Zstd.bitRead input 6 12) s)
    (h : Input domain w) (small : t 21 < 128) :
    WeightStartReturn domain w t a (weightStart input) s := by
  unfold weightStart
  cases eq : Zstd.wireReadFse Zstd.bitRead input 6 12 with
  | none =>
    rw [eq] at run
    obtain ⟨k,v,b,kept,hit⟩ := run
    exact ⟨k,v,b,kept,hit⟩
  | some pair =>
    obtain ⟨table,rest⟩ := pair
    rw [eq] at run
    obtain ⟨k,v,b,kept,info,result⟩ := run
    simp only [bind,Option.bind_some]
    split at result
    · next bad =>
      rw [badWeightMarker bad]
      exact ⟨k,v,b,kept,result⟩
    obtain ⟨stream,hit⟩ := result
    obtain ⟨left,u,marker,saved,data,count,width,log,shift,path⟩ :=
      stream.bits h kept info small hit
    rw [marker,Option.bind_some]
    by_cases short : left < 2*table.log
    · rw [if_pos short] at path
      rw [guard,if_neg (Nat.not_le.mpr short)]
      exact ⟨_,u,b,saved,path⟩
    have fits := Nat.le_of_not_gt short
    rw [if_neg short] at path
    rw [guard,if_pos fits]
    have valid : table.Valid 12 6 := by
      rw [← Zstd.readFse_eq] at eq
      exact Zstd.readFse_valid eq
    exact ⟨_,u,b,saved,info,valid,marker,fits,data,count,width,log,shift,path⟩

theorem weight_fse_agrees {payload : List Byte} (hit : Link.AtPC text domain s fuel (ZstdPC.block+86) t a)
    (h : Input domain w) (fixed : Fixed w t)
    (room : 320 ≤ sp w) (stack : Mapped domain 320 (sp w-320))
    (above : w 2 ≤ w 11) (start : w 11 ≤ t 22) (stop : t 22+t 21 ≤ w 11+w 12)
    (small : t 21 < 128) (payloadEq : weightInput t a = sequenceBytes payload)
    (capacity : 64 ≤ initial.size) :
    Zstd.Header.Fse.invoke (sequenceBytes payload) 6 12 initial =
        some (Zstd.wireReadFse Zstd.bitRead (sequenceBytes payload) 6 12) ∧
      Link.ThroughFills text domain
        (WeightStartReturn domain w t a (weightStart (sequenceBytes payload))) s := by
  obtain ⟨r,call,ready,entry⟩ := zstdWeightReader hit h fixed room stack above start stop
  obtain ⟨spec,run⟩ := Fse.read_fse_agrees ready.reader ready.storage entry call.link
    ready.nonnull ready.len ready.bytes (initial := initial) (by rw [call.max]; exact capacity)
  rw [call.max,call.size] at spec run
  rw [← payloadEq]
  exact ⟨spec,run.map fun _ reply =>
    (call.afterReader h fixed above start stop reply).start h small⟩

end Block

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel header n : Nat} {body bytes : List Byte} {b : Byte}

structure WeightPayload (t : Registers) (z : RAM) (payload : List Byte) : Prop where
  len : t 23 = payload.length
  bytes : ∀ i, i < payload.length → (z (t 12 + i)).toNat = Zstd.byteAt (sequenceBytes payload) i

private theorem sequenceBytes.index (xs : List Byte) (i : Nat) (hi : i < xs.length) :
    Zstd.byteAt (sequenceBytes xs) i = xs[i].toNat := by
  have inside : i < (sequenceBytes xs).size := by simpa [sequenceBytes,ByteArray.size] using hi
  rw [Zstd.byteAt,getElem?_pos _ i inside]
  simp [sequenceBytes,ByteArray.getElem_eq_getElem_data]

theorem WeightPayload.head (payload : WeightPayload t z (b::bytes)) :
    readLE z 1 (t 12) = b.toNat := by
  have first := payload.bytes 0 (by simp)
  rw [sequenceBytes.index _ _ (by simp)] at first
  exact first

theorem WeightPayload.after (payload : WeightPayload t z (b::bytes))
    (desc : Block.WeightHeader t r b.toNat (v 10)) (i : Nat)
    (inside : i < n) (room : n ≤ bytes.length) :
    (z (r 22 + i)).toNat = Zstd.byteAt (sequenceBytes (bytes.take n)) i := by
  rw [desc.data,Nat.add_assoc,payload.bytes _ (by simp; omega),
    sequenceBytes.index _ _ (by simp; omega),sequenceBytes.index _ _ (by simp; omega)]
  simp only [List.getElem_take,Nat.add_comm 1 i,List.getElem_cons_succ]

theorem WeightPayload.packed (payload : WeightPayload t z (b::bytes))
    (desc : Block.WeightHeader t r b.toNat (v 10)) (high : 128 ≤ b.toNat)
    (enough : weightSpan b.toNat ≤ bytes.length) :
    wireWeights b.toNat bytes = some (Block.Nibbles.values r z (b.toNat-127)) := by
  rw [wireWeights,if_neg (Nat.not_lt_of_ge high)]
  apply congrArg some
  unfold packedValues Block.Nibbles.values
  apply List.map_congr_left
  intro i mem
  have : i/2 < weightSpan b.toNat := by
    rw [List.mem_range] at mem
    rw [weightSpan,if_neg (Nat.not_lt_of_ge high)]
    omega
  rw [← payload.after desc _ this enough]
  rfl

structure TreePacket (domain : Nat → Prop) (v : Registers) (m : RAM) (w u t : Registers)
    (a : RAM) (body payload rest : List Byte) : Prop extends CodedFrame domain v m w u a body where
  admitted : body.length ≤ v 14
  kind : Block.kind (Block.byte u (frameRAM v a)) = 2
  enough : Block.codedWidth (Block.byte u (frameRAM v a)) ≤ u 12
  sizes : Block.CodedSizes u t (frameRAM v a)
  payloadBytes : WeightPayload t (Block.codedRAM u (frameRAM v a)) payload
  remaining : t 18 = rest.length
  suffix : ∀ i, i < rest.length →
    (Block.codedRAM u (frameRAM v a) (t 9 + i)).toNat = Zstd.byteAt (sequenceBytes rest) i
  literals : Zstd.wireReadLiterals Zstd.bitRead (sequenceBytes body) (v 14) none =
    codedLiterals (t 19) (t 8) payload rest

variable {payload rest : List Byte}

theorem TreePacket.rejected (pkt : TreePacket domain v m w u t a body payload rest)
    (bad : Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (sequenceBytes payload) = none) :
    residentWire (v 14) body = none := by
  apply wire_no_literals
  rw [pkt.literals]
  simp only [codedLiterals,bad,bind,Option.bind_none]

theorem zstdTreePacket {first : Byte} {tail : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (first::tail)) (kind : first.toNat%4 = 2) :
    Link.ThroughFills text domain (fun back =>
      (residentWire (v 14) (first::tail) = none ∧ DirectFailure domain v pc back) ∨
      ∃ w u t a payload rest k, TreePacket domain v m w u t a (first::tail) payload rest ∧
        Link.AtPC text domain back k (ZstdPC.block+79) t (Block.codedRAM u (frameRAM v a))) s := by
  apply (zstdInspectBody entry ram link h).map
  intro back result
  split at result
  case isFalse short => exact .inl ⟨by rw [residentWire,if_neg short],result⟩
  next admitted =>
  obtain ⟨w,u,a,k,ctx,hit⟩ := result
  have tag : Block.kind (Block.byte u (frameRAM v a)) = 2 := by
    rw [ctx.first,Block.kind,kind]
  have run := ctx.sizes hit h.toDirectEntry link (by omega)
  have wire := ctx.wireHeader kind
  dsimp only at run wire
  split at run
  · next short =>
    rw [if_pos short] at wire
    exact .inl ⟨wire_no_literals wire,run⟩
  next enough =>
  rw [if_neg enough] at wire
  split at run
  · next bad =>
    rw [if_pos bad] at wire
    exact .inl ⟨wire_no_literals wire,run⟩
  next good =>
  rw [if_neg good] at wire
  obtain ⟨t,k,sizes,next⟩ := run
  obtain ⟨len,left,data,suffix⟩ := ctx.wirePayload (Nat.le_of_not_gt enough) sizes.available
  refine .inr ⟨w,u,t,a,_,_,k,⟨ctx,admitted,tag,Nat.le_of_not_gt enough,sizes,
    ⟨sizes.size.trans len.symm,?_⟩,
    sizes.len.trans left.symm,?_,?_⟩,next⟩
  · rw [sizes.data,len]
    exact data
  · rw [sizes.next]
    exact suffix
  rw [sizes.form,sizes.count]
  exact wire

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000


variable {domain : Nat → Prop} {s : Cpu} {v w u t r j : Registers} {m a z : RAM}
  {pc fuel : Nat} {body bytes rest : List Byte} {b : Byte} {ws : List Nat}

/-- The weight representations converge at the histogram. Its
    result records both the total and the concrete machine path. -/
def WeightResult (domain : Nat → Prop) (v u t : Registers) (m : RAM)
    (b : Byte) (bytes : List Byte) (back : Cpu) :=
  ∃ ws j z, weightSpan b.toNat ≤ bytes.length ∧ wireWeights b.toNat bytes = some ws ∧
    Block.WeightList domain u t j m z ws (weightSpan b.toNat) (v 10) ∧
    Block.Histogram.Result text domain back ZstdPC.block j z ws

theorem TreePacket.packed (pkt : TreePacket domain v m w u t a body (b::bytes) rest)
    (h : DirectEntry domain v) (link : v 1 = address pc) (space : v 10+5120 < 2^64)
    (desc : Block.WeightHeader t r b.toNat (v 10)) (high : 128 ≤ b.toNat)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+281) r (Block.codedRAM u (frameRAM v a))) :
    (residentWire (v 14) body = none ∧ DirectFailure domain v pc s) ∨
    WeightResult domain v u t (Block.codedRAM u (frameRAM v a)) b bytes s := by
  have len := pkt.payloadBytes.len
  rw [List.length_cons] at len
  have remaining : r 23 = bytes.length := by rw [desc.remaining,len]; omega
  have span : weightSpan b.toNat = (b.toNat-127+1)/2 := by
    rw [weightSpan,if_neg (Nat.not_lt_of_ge high)]
  have live : 0 < t 23 := by omega
  have small : b.toNat < 256 := b.isLt
  have run := pkt.toCodedFrame.packed h link pkt.sizes live desc high small hit
  dsimp only at run
  split at run
  · next short =>
    exact .inl ⟨pkt.rejected (wireTreeShort (by omega)),run⟩
  next enough =>
  obtain ⟨j,k,state,_,_,atLoop⟩ := run
  let mem := Block.codedRAM u (frameRAM v a)
  have input := state.histogram (m := mem) pkt.input pkt.sizes desc live space (by omega)
    (by omega) (by omega)
  have loaded := Block.WeightList.packed pkt.sizes desc state (by omega) input
  rw [← span] at loaded
  exact .inr ⟨_,j,_,by omega,pkt.payloadBytes.packed desc high (by omega),loaded,
    Block.zstdHistogram atLoop input⟩

private theorem TreePacket.reader (pkt : TreePacket domain v m w u t a body (b::bytes) rest)
    (h : LiteralEntry domain v m body) (space : TablesStorage domain v m)
    (desc : Block.WeightHeader t r b.toNat (v 10)) (small : b.toNat < 128)
    (enough : b.toNat ≤ bytes.length)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+86) r (Block.codedRAM u (frameRAM v a))) :
    Link.ThroughFills text domain (Block.WeightStartReturn domain u r
      (Block.codedRAM u (frameRAM v a))
      (Block.weightStart (sequenceBytes (bytes.take b.toNat)))) s := by
  have len := pkt.payloadBytes.len
  rw [List.length_cons] at len
  have header : r 21 = b.toNat := desc.byte.trans (if_pos small)
  have byteEq : Block.weightInput r (Block.codedRAM u (frameRAM v a)) =
      sequenceBytes (bytes.take b.toNat) := by
    apply Block.weightInput.eq
    · rw [List.length_take,header,Nat.min_eq_left enough]
    exact fun i hi => pkt.payloadBytes.after desc i (by omega) enough
  have := space.room
  have := pkt.call.sp
  have := pkt.input.top
  have := h.top
  have := h.innerTop
  have := h.dataAbove
  have data : u 11 = v 11+(sizeField (v 14)).length := pkt.call.data.trans pkt.layout.ptr
  obtain ⟨lo,hi⟩ := pkt.sizes.extent (by omega)
  have := desc.data
  have stack : Mapped domain 320 (Block.sp u-320) :=
    fun i l r => space.stack i (by omega) (by omega)
  exact (Block.weight_fse_agrees hit pkt.input (desc.fixed pkt.sizes.toFixed)
    (by omega) stack (by omega) (by omega) (by omega) (by omega) byteEq
    (initial := Array.replicate 64 0) (by simp)).2

private theorem TreePacket.fseResult (pkt : TreePacket domain v m w u t a body (b::bytes) rest)
    (h : LiteralEntry domain v m body) (link : v 1 = address pc)
    (space : v 10+5120 < 2^64)
    (desc : Block.WeightHeader t r b.toNat (v 10)) (small : b.toNat < 128)
    (enough : b.toNat ≤ bytes.length)
    (reply : Block.WeightStartReturn domain u r (Block.codedRAM u (frameRAM v a))
      (Block.weightStart (sequenceBytes (bytes.take b.toNat))) s) :
    (residentWire (v 14) body = none ∧ DirectFailure domain v pc s) ∨
    WeightResult domain v u t (Block.codedRAM u (frameRAM v a)) b bytes s := by
  have span : weightSpan b.toNat = b.toNat := if_pos small
  have room : weightSpan b.toNat ≤ bytes.length := by rwa [span]
  have invalid (fail : wireWeights b.toNat bytes = none) : residentWire (v 14) body = none :=
    pkt.rejected (wireTreeRejected room (by simp [fail]))
  obtain ⟨k,x,z,kept,start⟩ := reply
  have callers := pkt.toCodedFrame.keep h.toDirectEntry
    (pkt.toCodedFrame.callers h.toDirectEntry (Block.codedRAM.scratch _ _)) kept.above
  have read : wireWeights b.toNat bytes =
      Zstd.readWeights Zstd.wireBuildFse Zstd.bitRead (sequenceBytes (bytes.take b.toNat)) := by
    rw [wireWeights,span,if_pos small]
  rw [Block.weightStart.readWeights] at read
  cases init : Block.weightStart (sequenceBytes (bytes.take b.toNat)) with
  | none =>
    rw [init,Option.bind_none] at read
    rw [init] at start
    exact .inl ⟨invalid read,pkt.toCodedFrame.reject h.toDirectEntry link kept.toFixed callers start⟩
  | some stage =>
    obtain ⟨table,stream,left⟩ := stage
    rw [init,Option.bind_some] at read
    rw [init] at start
    obtain ⟨ready,valid,marker,fit,data,pos,width,depth,shift,hit⟩ := start
    have len := pkt.payloadBytes.len
    rw [List.length_cons] at len
    have header : r 21 = b.toNat := desc.byte.trans (if_pos small)
    have := h.innerTop
    have := h.top
    have := h.dataAbove
    have := pkt.call.sp
    have src := pkt.call.data.trans pkt.layout.ptr
    obtain ⟨lo,hi⟩ := pkt.sizes.extent (by omega)
    have := desc.data
    have := desc.remaining
    have run := Block.Weights.run hit pkt.input kept ready (fun _ hi => valid.start hi) marker
      fit data pos width depth shift (by rw [desc.workspace]; exact space)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at read
    rw [← read] at run
    cases weights : wireWeights b.toNat bytes with
    | none =>
      rw [weights] at run
      obtain ⟨k,j,d,same,stable,failed⟩ := run
      have saved := pkt.toCodedFrame.keep h.toDirectEntry callers
        (z := d) (fun i lo => stable i (.inr (by omega)))
      exact .inl ⟨invalid weights,
        pkt.toCodedFrame.reject h.toDirectEntry link same.toFixed saved failed⟩
    | some ws =>
      rw [weights] at run
      obtain ⟨k,j,d,fin,go⟩ := run
      have loaded := Block.WeightList.fse desc small kept fin
      rw [← span] at loaded
      exact .inr ⟨ws,j,d,room,weights,loaded,Block.zstdHistogramCleared go fin.histogram fin.cleared⟩

theorem TreePacket.weights {payload : List Byte}
    (pkt : TreePacket domain v m w u t a body payload rest)
    (h : LiteralEntry domain v m body) (link : v 1 = address pc)
    (space : TablesStorage domain v m)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+79) t (Block.codedRAM u (frameRAM v a))) :
    Link.ThroughFills text domain (fun back =>
      (residentWire (v 14) body = none ∧ DirectFailure domain v pc back) ∨
      ∃ b bytes, payload = b::bytes ∧
        WeightResult domain v u t (Block.codedRAM u (frameRAM v a)) b bytes back) s := by
  have ctx := pkt.toCodedFrame
  have scratch := Block.codedRAM.scratch u (frameRAM v a)
  have callers := ctx.callers h.toDirectEntry scratch
  have work := space.dest
  cases payload with
  | nil =>
    have fail := Block.zstdWeightEmpty hit pkt.payloadBytes.len
    exact .done (.inl ⟨pkt.rejected wireTreeEmpty,
      ctx.reject h.toDirectEntry link pkt.sizes.toFixed callers fail⟩)
  | cons b bytes =>
    have len := pkt.payloadBytes.len
    rw [List.length_cons] at len
    obtain ⟨r,desc,go⟩ :=
      ctx.weight h.toDirectEntry pkt.sizes hit (by omega) pkt.payloadBytes.head
    have done (back : Cpu)
        (result : (residentWire (v 14) body = none ∧ DirectFailure domain v pc back) ∨
          WeightResult domain v u t (Block.codedRAM u (frameRAM v a)) b bytes back) :
        (residentWire (v 14) body = none ∧ DirectFailure domain v pc back) ∨
        ∃ x xs, b::bytes = x::xs ∧
          WeightResult domain v u t (Block.codedRAM u (frameRAM v a)) x xs back :=
      result.imp_right (fun ok => ⟨b,bytes,rfl,ok⟩)
    split at go
    case isFalse high =>
      exact .done (done s (pkt.packed h.toDirectEntry link (by omega) desc
        (Nat.le_of_not_gt high) go))
    next small =>
    have check := Block.zstdWeightFseCheck go desc.byte small
    have := desc.remaining
    split at check
    · next short =>
      have bad : bytes.length < weightSpan b.toNat := by
        rw [weightSpan,if_pos small]
        omega
      exact .done (.inl ⟨pkt.rejected (wireTreeShort bad),
        ctx.reject h.toDirectEntry link (desc.fixed pkt.sizes.toFixed) callers check⟩)
    next fits =>
    have enough : b.toNat ≤ bytes.length := by omega
    apply (pkt.reader h space desc small enough check).map
    intro back reply
    exact done back (pkt.fseResult h link (by omega) desc small enough reply)

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Block.LastWeight

def tree (ws : List Nat) : Zstd.Huffman :=
  ⟨log ws, (List.range' 1 (log ws)).flatMap fun w =>
    (full ws).zipIdx.filterMap fun (v, s) =>
      if v = w then some (Zstd.weightSize w, Zstd.Code.mk s.toUInt8 (log ws+1-w).toUInt8)
      else none⟩

end Block.LastWeight

variable {domain : Nat → Prop} {s : Cpu} {v w u t r j : Registers} {m a z : RAM}
  {pc fuel : Nat} {body bytes rest : List Byte} {b : Byte} {ws : List Nat}

open Block.LastWeight in
private def finishTree (input : ByteArray) (n : Nat) (ws : List Nat) :
    Option (Zstd.Huffman × ByteArray) := do
  guard (ws.all (· ≤ 11))
  guard (0 < Block.Histogram.sum ws ∧ Block.Histogram.sum ws < 2048)
  guard (gap ws = 2^(gap ws).log2)
  guard (2 ≤ ones ws ∧ ones ws%2 = 0)
  return (tree ws,input.extract n input.size)

open Classical Block.LastWeight in
private theorem treeChecks (input : ByteArray) (n : Nat) (hist : Block.Histogram.valid ws) :
    finishTree input n ws =
    if valid ws then some (tree ws,input.extract n input.size) else none := by
  rw [finishTree,guard,if_pos hist.1]
  by_cases power : gap ws = 2^(gap ws).log2
  · by_cases count : 2 ≤ ones ws ∧ ones ws%2 = 0
    · rw [if_pos (show valid ws from ⟨power,count⟩)]
      simp only [guard,if_pos hist.2,if_pos power,if_pos count]
      rfl
    rw [if_neg (show ¬ valid ws from fun ok => count ok.2)]
    simp only [guard,if_pos hist.2,if_pos power,if_neg count]
    rfl
  rw [if_neg (show ¬ valid ws from fun ok => power ok.1)]
  simp only [guard,if_pos hist.2,if_neg power]
  rfl

open Classical Block.LastWeight in
theorem wireTreeOfWeights (enough : weightSpan b.toNat ≤ bytes.length)
    (read : wireWeights b.toNat bytes = some ws) (hist : Block.Histogram.valid ws) :
    Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (sequenceBytes (b::bytes)) =
      if valid ws then some (tree ws,sequenceBytes (bytes.drop (weightSpan b.toNat)))
      else none := by
  have slice := sequenceBytes.payload (b::bytes) 1 (weightSpan b.toNat) (by simp; omega)
  rw [List.drop_succ_cons,List.drop_zero] at slice
  let next := finishTree (sequenceBytes (b::bytes)) (weightSpan b.toNat+1)
  have parse : Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (sequenceBytes (b::bytes)) =
      (wireWeights b.toNat bytes).bind next := by
    simp only [Zstd.readHuffman,firstLiteralByte,bind,Option.bind_some,← weightSpan.eq_def,slice]
    unfold wireWeights
    by_cases low : b.toNat < 128
    · rw [if_pos low,if_pos low]
      rfl
    rw [if_neg low,if_neg low]
    rfl
  rw [parse,read,Option.bind_some]
  unfold next
  rw [treeChecks _ _ hist,sequenceBytes.drop,List.drop_succ_cons]

/-- The first 5120 bytes contain the three sequence tables. The
    2048 packed halfwords for the Huffman tree follow them. -/
structure TreeStorage (domain : Nat → Prop) (v : Registers) (m : RAM) : Prop
    extends TablesStorage domain v m where
  codes : Mapped domain 4096 (v 10+5120)
  top : v 10+9216 ≤ 2^64
  source : v 10+9216 ≤ v 11 ∨ v 11+v 12 ≤ v 10

open Block.LastWeight in
theorem completeRanks (hist : Block.Histogram.valid ws) (tree : valid ws) :
    (∀ w ∈ full ws, w ≤ log ws) ∧
      Block.Canonical.rankStart (full ws) (log ws+1) = 2^log ws :=
  Zstd.last_rank (ws := ws) (total := Block.Histogram.sum ws) rfl
    (Nat.ne_of_gt hist.2.1) tree.1

open Block.LastWeight in
theorem packedCell {x : Registers} {i : Nat} (hist : Block.Histogram.valid ws)
    (accepted : valid ws) (small : ws.length ≤ 255)
    (written : Block.Canonical.Written x z (full ws) (full ws) (log ws))
    (inside : i < 2^log ws) :
    ∃ c, (Zstd.expand (tree ws).runs)[i]? = some c ∧
      0 < c.bits.toNat ∧ c.bits.toNat ≤ log ws ∧
      readLE z 2 (x 20+2 * i) = c.symbol.toNat*256+c.bits.toNat := by
  have high : log ws ≤ 11 := (Nat.log2_lt (Nat.ne_of_gt hist.2.1)).mpr hist.2.2
  obtain ⟨before,after,w,j,split,lo,hi,bound,addr,value⟩ :=
    Zstd.rank_cell (ws := full ws) (log := log ws) (completeRanks hist accepted).2 inside
  have fit : (log ws+1-w).toUInt8.toNat = log ws+1-w := Nat.mod_eq_of_lt (by omega)
  refine ⟨_,value,?_,?_,?_⟩
  · change 0 < (log ws+1-w).toUInt8.toNat
    omega
  · change (log ws+1-w).toUInt8.toNat ≤ log ws
    omega
  have index : Block.Canonical.cursor (full ws) before w+j = i := addr
  have cell := written before w after split lo j bound
  rw [index] at cell
  have len : before.length < 256 := by
    rw [full] at split
    have := congrArg List.length split
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    omega
  change readLE z 2 (Block.Canonical.cell x i) = _
  rw [cell]
  change _ = before.length%256*256+(log ws+1-w)%256
  rw [Nat.mod_eq_of_lt len,Nat.mod_eq_of_lt (by omega : log ws+1-w < 256)]
  rfl

open Block Block.LastWeight in
theorem canonicalInput {x y : Registers} {d : RAM} {n : Nat}
    (pkt : TreePacket domain v m w u t a body (b::bytes) rest)
    (h : DirectEntry domain v) (space : TreeStorage domain v m)
    (loaded : WeightList domain u t j (codedRAM u (frameRAM v a)) z ws n (v 10))
    (hist : Histogram.valid ws) (accepted : valid ws)
    (base : Histogram.Base j x) (same : Keep x y) (built : Success j y d ws)
    (data : ∀ i e, (full ws)[i]? = some e → (d (j 2+212 + i)).toNat = e) :
    Canonical.Input domain y d (full ws) (log ws) := by
  have high : log ws ≤ 11 := (Nat.log2_lt (Nat.ne_of_gt hist.2.1)).mpr hist.2.2
  have cap : 2^log ws ≤ 2048 := Nat.pow_le_pow_right (by decide : 0 < 2) high
  have len : (full ws).length ≤ 256 := by
    have := loaded.input.small
    simp only [full,List.length_append,List.length_cons,List.length_nil]
    omega
  have := loaded.stack
  have := pkt.input.top
  have := pkt.input.fits 2
  have := pkt.call.sp
  have := space.above
  have := space.top
  have := h.innerTop
  have := h.top
  have spEq := (same 2 (by decide)).trans (base.keep 2 (by decide))
  have dest : y 20 = v 10+5120 := by rw [same 20 (by decide),base.work,loaded.workspace]
  obtain ⟨bound,size⟩ := completeRanks hist accepted
  refine ⟨?_,len,built.even,built.depth,Nat.zero_lt_succ _,high,bound,size,by omega,
    ?_,?_,?_,?_,by omega,?_,?_⟩
  · rw [same 11 (by decide),base.keep 11 (by decide),loaded.count]
    simp [full]
  · exact fun i lo hi => pkt.input.mapped i (by omega) (by omega)
  · rw [spEq]; exact data
  · rw [spEq]; exact loaded.input.bins
  · intro i _ lo
    unfold Histogram.slot
    rw [spEq]
    exact built.bins i (by omega)
  · unfold Canonical.cell
    omega
  exact fun i lo hi => space.codes i (by omega) (by omega)

open Block in
theorem TreePacket.stream {q : Registers}
    (pkt : TreePacket domain v m w u t a body (b::bytes) rest)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m)
    (memory : TreeMemory u (v 10) (codedRAM u (frameRAM v a)) z)
    (n : Nat) (enough : n ≤ bytes.length)
    (dec : q 8 = t 8) (ptr : q 12 = t 12+1+n)
    (len : q 23 = t 23-1-n) (stackEq : q 2 = sp u) :
    Streams.Input domain q z (sequenceBytes (bytes.drop n)) := by
  have total := pkt.payloadBytes.len
  rw [List.length_cons] at total
  have source := pkt.sizes.extent (by omega)
  have := pkt.call.sp
  have := pkt.input.top
  have := pkt.call.state
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := h.small
  have := pkt.sizes.fits
  have := pkt.call.limit
  have := pkt.input.range
  have := pkt.call.data.trans pkt.layout.ptr
  have := pkt.call.len.trans pkt.layout.len
  have := pkt.admitted
  have size : (sequenceBytes (bytes.drop n)).size = bytes.length-n := by
    simp [sequenceBytes,ByteArray.size]
  refine ⟨by rw [dec,pkt.sizes.count]; omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · exact fun i lo hi => pkt.input.source i (by omega) (by omega)
  intro i inside
  have endOf : u 11+u 12 = v 11+v 12 := by
    have len := h.source.length
    rw [List.length_append] at len
    omega
  have := space.source
  rw [memory _ (by omega) (by omega) (by omega) (by omega),
    show q 12 + i = t 12 + (n + i+1) by omega,
    pkt.payloadBytes.bytes _ (by rw [List.length_cons]; omega),
    sequenceBytes.index _ _ (by rw [List.length_cons]; omega),
    sequenceBytes.index _ _ (by rw [List.length_drop]; omega)]
  simp only [List.getElem_cons_succ,List.getElem_drop]

/-- All fields needed at the first instruction after the tree. -/
structure TreeInstalled (domain : Nat → Prop) (v u t q : Registers) (m z : RAM)
    (tree : Zstd.Huffman) (stream : ByteArray) : Prop extends Block.Fixed u q where
  input : Block.Streams.Input domain q z stream
  extent : v 11 ≤ q 12 ∧ q 12+stream.size ≤ v 11+v 12
  depth : readLE z 4 (u 10+8) = tree.log
  lo : 0 < tree.log
  hi : tree.log ≤ 11
  table : ∀ i, i < 2^tree.log → ∃ c, (Zstd.expand tree.runs)[i]? = some c ∧
    0 < c.bits.toNat ∧ c.bits.toNat ≤ tree.log ∧
    readLE z 2 (v 10+5120+2 * i) = c.symbol.toNat*256+c.bits.toNat
  header : ∀ i, i ∈ [8,9,10,13,14,18,19] → q i = t i
  mem : Block.TreeMemory u (v 10) m z

open Block Block.LastWeight in
theorem TreePacket.install {x y q : Registers} {c d e : RAM} {n : Nat}
    (pkt : TreePacket domain v m w u t a body (b::bytes) rest)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m)
    (loaded : WeightList domain u t j (codedRAM u (frameRAM v a)) z ws n (v 10))
    (enough : n ≤ bytes.length) (hist : Histogram.valid ws) (accepted : valid ws)
    (base : Histogram.Base j x) (bins : Histogram.Bins j z c ws)
    (same : Keep x y) (stable : Stable j c d ws) (built : Success j y d ws)
    (fixed : Fixed u y) (huff : Canonical.Input domain y d (full ws) (log ws))
    (sym : Canonical.Symbol y q (full ws) (log ws) (full ws).length)
    (prog : Canonical.Progress y d e (full ws) (full ws) (log ws)) :
    TreeInstalled domain v u t q (codedRAM u (frameRAM v a)) e (tree ws)
      (sequenceBytes (bytes.drop n)) := by
  have mem := prog.memory loaded pkt.sizes.state base bins same stable huff
  have safe := sym.keep.fixed fixed
  have work : y 20 = v 10+5120 := by rw [same 20 (by decide),base.work,loaded.workspace]
  have header (i : Nat) (used : i ∈ [8,9,10,13,14,18,19]) : q i = t i := by
    simp at used
    rw [sym.keep i (by simp; omega),same i (by simp; omega),base.keep i (by simp; omega)]
    rcases used with h|h|h|h|h|h|h <;> subst i
    · exact loaded.header 8 (by decide)
    · exact loaded.header 9 (by decide)
    · exact loaded.state
    · exact loaded.output
    · exact loaded.limit
    · exact loaded.header 18 (by decide)
    exact loaded.header 19 (by decide)
  have ptr : q 12 = t 12+1+n := by
    rw [sym.keep 12 (by decide),same 12 (by decide),base.next,loaded.src,loaded.span]
  have len : q 23 = t 23-1-n := by
    rw [sym.keep 23 (by decide),same 23 (by decide),base.left,loaded.len,loaded.span]
  have slice := pkt.stream h space mem n enough (header 8 (by decide)) ptr len safe.stack
  refine ⟨safe,slice,?_,?_,huff.lo,huff.hi,?_,header,mem⟩
  · have total := pkt.payloadBytes.len
    rw [List.length_cons] at total
    have := pkt.sizes.extent (by omega)
    have := slice.length
    have := pkt.call.data.trans pkt.layout.ptr
    have := pkt.call.len.trans pkt.layout.len
    have size := h.source.length
    rw [List.length_append] at size
    omega
  · have logAt := built.stored
    rw [loaded.state,pkt.sizes.state] at logAt
    exact (Canonical.Stable.log h.toDirectEntry pkt.toCodedFrame space.above fixed.stack
      work prog.stable huff.hi).trans logAt
  intro i inside
  rw [← work]
  exact packedCell hist accepted loaded.input.small prog.written inside

open Block Block.LastWeight in
theorem TreePacket.build (pkt : TreePacket domain v m w u t a body (b::bytes) rest)
    (h : LiteralEntry domain v m body) (link : v 1 = address pc)
    (space : TreeStorage domain v m)
    (result : WeightResult domain v u t (codedRAM u (frameRAM v a)) b bytes s) :
    (residentWire (v 14) body = none ∧ DirectFailure domain v pc s) ∨
      ∃ tree stream q d k,
        Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (sequenceBytes (b::bytes)) =
          some (tree,stream) ∧
        TreeInstalled domain v u t q (codedRAM u (frameRAM v a)) d tree stream ∧
        Link.AtPC text domain s k (ZstdPC.block+213) q d := by
  obtain ⟨ws,j,z,enough,weights,loaded,run⟩ := result
  have ctx := pkt.toCodedFrame
  have kept := ctx.keep h.toDirectEntry
    (ctx.callers h.toDirectEntry (codedRAM.scratch _ _)) loaded.mem.above
  have checked := ctx.ranked h.toDirectEntry link loaded.input loaded.toFixed
    (loaded.state.trans pkt.sizes.state) kept run
  split at checked
  case isFalse invalid =>
    refine .inl ⟨pkt.rejected ?_,checked⟩
    by_cases hist : Histogram.valid ws
    · rw [wireTreeOfWeights enough weights hist,if_neg (fun ok => invalid ⟨hist,ok⟩)]
    apply wireTreeRejected enough
    intro other read
    rw [weights,Option.some.injEq] at read
    exact read ▸ hist
  next validWeights =>
  obtain ⟨hist,accepted⟩ := validWeights
  obtain ⟨x,y,c,d,k,base,bins,same,stable,built,data,fixed,_,hit⟩ := checked
  have input := canonicalInput pkt h.toDirectEntry space loaded hist accepted base same built data
  obtain ⟨steps,q,e,sym,progress,back⟩ := zstdCanonical hit input
  refine .inr ⟨tree ws,_,q,e,steps,?_,
    pkt.install h space loaded enough hist accepted base bins same stable built fixed
      input sym progress,back⟩
  rw [wireTreeOfWeights enough weights hist,if_pos accepted]

/-- A new-tree block either rejects with the wire decoder or enters
    stream setup with the same tree and remaining bytes. Every active
    table cell has the wire decoder's symbol and bit width. -/
theorem zstdResidentTree {first : Byte} {tail : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (first::tail)) (kind : first.toNat%4 = 2)
    (space : TreeStorage domain v m) :
    Link.ThroughFills text domain (fun back =>
      (residentWire (v 14) (first::tail) = none ∧ DirectFailure domain v pc back) ∨
      ∃ w u t a payload rest tree stream q d k,
        TreePacket domain v m w u t a (first::tail) payload rest ∧
        Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (sequenceBytes payload) =
          some (tree,stream) ∧
        TreeInstalled domain v u t q (Block.codedRAM u (frameRAM v a)) d tree stream ∧
        Link.AtPC text domain back k (ZstdPC.block+213) q d) s := by
  apply (zstdTreePacket entry ram link h kind).bind
  rintro back (fail | ⟨w,u,t,a,payload,rest,k,pkt,hit⟩)
  · exact .done (.inl fail)
  apply (pkt.weights h link space.toTablesStorage hit).map
  rintro next (fail | ⟨b,bytes,rfl,result⟩)
  · exact .inl fail
  rcases pkt.build h link space result with fail | ⟨tree,stream,q,d,n,read,installed,go⟩
  · exact .inl fail
  exact .inr ⟨w,u,t,a,_,rest,tree,stream,q,d,n,pkt,read,installed,go⟩

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Block.Streams

open Zstd.LiteralSource (Segment remaining stream parts streams)
open RestrictedC (zstdLiteralProgram)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

/-- A segment owns exactly the byte slice consumed when its cursor
    was initialized. The next cursor begins at the end of that slice,
    and the final cursor ends at the payload boundary. -/
inductive Layout (v : Registers) (tree : Zstd.Huffman) (input : ByteArray) :
    Nat → Nat → List Nat → RAM → List Segment → RAM → Prop where
  | nil (slot a) : Layout v tree input slot input.size [] a [] a
  | cons {slot off stop left quota quotas a b ss}
      (lo : off ≤ stop) (hi : stop ≤ input.size)
      (bits : Zstd.startBits (input.extract off stop) = some left)
      (empty : off ≠ 0 → quota = 0 → left = 0)
      (next : Layout v tree input (slot+16) stop quotas (cursor v a slot off left) ss b) :
      Layout v tree input slot off (quota::quotas) a
        (stream tree (input.extract off stop) left quota :: ss) b

def initialRAM (v : Registers) (m : RAM) (input : ByteArray) (four : Bool) : Option RAM :=
  if four then fourRAM v m input
  else (Zstd.startBits input).map (cursor v (setup v m (v 8)) 112 0)

def quotas (count : Nat) (four : Bool) : List Nat :=
  let q := (count+3)/4
  if four then [q,q,q,count-3*q] else [count]

structure Plan (v : Registers) (m : RAM) (tree : Zstd.Huffman) (input : ByteArray) (four : Bool)
    (ss : List Segment) (b : RAM) : Prop where
  enough : four → 6 ≤ v 8
  layout : Layout v tree input 112 (if four then 6 else 0) (quotas (v 8) four)
    (setup v m (if four then (v 8+3)/4 else v 8)) ss b

variable {v : Registers} {m a b : RAM} {input : ByteArray} {tree : Zstd.Huffman}
  {ss : List Segment} {qs js : List Nat} {slot off left i : Nat}

private theorem planned {four : Bool} {segs : Option (List Segment)} {out : Option RAM}
    (enough : four → 6 ≤ v 8)
    (layout : Option.Rel
      (Layout v tree input 112 (if four then 6 else 0) (quotas (v 8) four)
        (setup v m (if four then (v 8+3)/4 else v 8))) segs out) :
    Option.Rel (Plan v m tree input four) segs out := by
  cases layout with
  | none => exact .none
  | some ok => exact .some ⟨enough,ok⟩

private theorem prepend {n : Nat} {wireTail : Option (List Segment)} {ramTail : Option RAM}
    (room : off+n ≤ input.size) (many : 6 ≤ v 8)
    (bits : Zstd.startBits (input.extract off (off+n)) = some left)
    (tail : Option.Rel
      (Layout v tree input (slot+16) (off+n) qs (cursor v a slot off left)) wireTail ramTail) :
    Option.Rel (Layout v tree input slot off ((v 8+3)/4::qs) a)
      (wireTail.bind fun segs =>
        some (stream tree (input.extract off (off+n)) left ((v 8+3)/4) :: segs)) ramTail := by
  cases tail with
  | none => exact .none
  | some ok => exact .some (.cons (by omega) room bits (by omega) ok)

private theorem wirePart (fits : off ≤ input.size) (many : 6 ≤ v 8)
    (jump : 2 * i+2 ≤ input.size) (more : RAM → Nat → Option RAM)
    (next : ∀ b p, p ≤ input.size →
      Option.Rel (Layout v tree input (slot+16) p qs b)
        (parts tree input (v 8) ((v 8+3)/4) p js) (more b p)) :
    Option.Rel (Layout v tree input slot off ((v 8+3)/4::qs) a)
      (parts tree input (v 8) ((v 8+3)/4) off (i::js))
      (partRAM v a input slot off (Zstd.little input (2 * i) 2) more) := by
  rw [parts,partRAM.eq fits]
  simp only [show zstdLiteralProgram.jumpWidth = 2 from rfl,Zstd.le,guard,if_pos jump,
    pure,bind,Option.bind_some]
  by_cases room : off+Zstd.little input (2 * i) 2 ≤ input.size
  · simp only [Zstd.slice,guard,if_pos room,pure,bind,Option.bind_some]
    cases bits : Zstd.startBits (input.extract off (off+Zstd.little input (2 * i) 2)) with
    | none => exact .none
    | some left => exact prepend room many bits (next _ _ room)
  simp only [Zstd.slice,guard,if_neg room,pure,bind]
  exact .none

private theorem wireLast (fits : off ≤ input.size) :
    Option.Rel (Layout v tree input 160 off [v 8-3*((v 8+3)/4)] a)
      (parts tree input (v 8) ((v 8+3)/4) off []) (lastRAM v a input off) := by
  rw [parts,lastRAM.eq fits,show zstdLiteralProgram.jumps = 3 from rfl]
  cases bits : Zstd.startBits (input.extract off input.size) with
  | none => exact .none
  | some left =>
    by_cases good : 3*((v 8+3)/4) < v 8 ∨ left = 0
    · simp only [guard,if_pos good,bind,pure,Option.bind_some]
      exact .some (.cons fits (Nat.le_refl _) bits (by omega) (.nil ..))
    simp only [guard,if_neg good,bind,pure,Option.bind_some]
    exact .none

private theorem fourShort (short : input.size < 6) (tree : Zstd.Huffman) (count : Nat) :
    parts tree input count ((count+3)/4) 6 [0,1,2] = none := by
  rw [parts]
  cases Zstd.le input (zstdLiteralProgram.jumpWidth * 0) zstdLiteralProgram.jumpWidth with
  | none => rfl
  | some n =>
    simp only [Zstd.slice,guard,if_neg (by omega : ¬6+n ≤ input.size),bind,pure,Option.bind_some]
    rfl

theorem wire (v : Registers) (m : RAM) (tree : Zstd.Huffman) (input : ByteArray) (four : Bool) :
    Option.Rel (Plan v m tree input four) (streams tree input (v 8) four)
      (initialRAM v m input four) := by
  cases four with
  | false =>
    apply planned (by simp)
    change Option.Rel (Layout v tree input 112 0 [v 8] (setup v m (v 8)))
      ((Zstd.startBits input).bind fun left => some [stream tree input left (v 8)])
      ((Zstd.startBits input).map (cursor v (setup v m (v 8)) 112 0))
    cases bits : Zstd.startBits input with
    | none => exact .none
    | some left =>
      have ok := Layout.cons (tree := tree) (slot := 112) (quota := v 8)
        (Nat.zero_le _) (Nat.le_refl input.size) (by rwa [ByteArray.extract_zero_size]) (by omega)
        (Layout.nil _ (cursor v (setup v m (v 8)) 112 0 left))
      rw [ByteArray.extract_zero_size] at ok
      exact .some ok
  | true =>
    change Option.Rel (Plan v m tree input true)
      (do guard (6 ≤ v 8); parts tree input (v 8) ((v 8+3)/4) 6 [0,1,2])
      (fourRAM v m input)
    by_cases many : 6 ≤ v 8
    · simp only [fourRAM,guard,if_pos many,pure,bind,Option.bind_some]
      by_cases short : input.size < 6
      · rw [fourShort short,if_pos (.inr short)]
        exact .none
      rw [if_neg (by omega)]
      apply planned (fun _ => many)
      unfold quotas
      simp only [↓reduceIte]
      apply wirePart (by omega) many (by omega) (fun b p => secondRAM v b input p)
      intro b p fits
      unfold secondRAM
      apply wirePart fits many (by omega) (fun c q => thirdRAM v c input q)
      intro c q fits
      unfold thirdRAM
      apply wirePart fits many (by omega) (fun d r => lastRAM v d input r)
      exact fun _ _ room => wireLast room
    simp only [fourRAM,guard,if_neg many,if_pos (by omega : v 8 < 6 ∨ input.size < 6),pure,bind]
    exact .none

variable {domain : Nat → Prop} {four : Bool} {seg : Segment}

theorem wire_none (v : Registers) (m : RAM) (tree : Zstd.Huffman) (input : ByteArray)
    (four : Bool) :
    streams tree input (v 8) four = none ↔ initialRAM v m input four = none := by
  have same := wire v m tree input four
  cases x : streams tree input (v 8) four <;> cases y : initialRAM v m input four <;>
    simp_all

theorem wire_some (ok : streams tree input (v 8) four = some ss) (m : RAM) :
    ∃ b, initialRAM v m input four = some b ∧ Plan v m tree input four ss b := by
  have same := wire v m tree input four
  rw [ok] at same
  cases out : initialRAM v m input four with
  | none => rw [out] at same; cases same
  | some b =>
    rw [out] at same
    exact ⟨b,rfl,Option.rel_some_some.mp same⟩

theorem Layout.available (h : Layout v tree input slot off qs a ss b) :
    ss.map Segment.available = qs := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih =>
    rw [List.map_cons,ih]
    rfl

theorem Plan.remaining (plan : Plan v m tree input four ss b) : remaining ss = v 8 := by
  rw [Zstd.LiteralSource.remaining,plan.layout.available]
  have := plan.enough
  cases four <;> simp [quotas] at * <;> omega

theorem Layout.kept (h : Layout v tree input slot off qs a ss b) (p : Nat)
    (away : p < v 2+slot ∨ v 2+slot+16*qs.length ≤ p) : b p = a p := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih =>
    rw [List.length_cons] at away
    rw [ih (by omega),cursor,store_outside _ _ _ _ _ (by omega),
      store_outside _ _ _ _ _ (by omega)]

private theorem limits (count : Nat) (four : Bool) :
    112+16*(quotas count four).length ≤ 176 := by
  cases four <;> simp [quotas]

theorem Plan.stable (plan : Plan v m tree input four ss b) : Stable v m b := by
  intro p away
  have := limits (v 8) four
  rw [plan.layout.kept p (by omega)]
  exact stableSetup _ _ _ p away

theorem Plan.fields (plan : Plan v m tree input four ss b) (h : Input domain v m input) :
    let q := if four then (v 8+3)/4 else v 8
    readLE b 4 (v 2+176) = 0 ∧ readLE b 4 (v 2+180) = q ∧ readLE b 4 (v 2+184) = q := by
  let q := if four then (v 8+3)/4 else v 8
  have fits : q < 256^4 := by have := h.count; unfold q; split <;> omega
  have := limits (v 8) four
  have stored (p : Nat) (lo : v 2+176 ≤ p) :
      readLE b 4 p = readLE (setup v m q) 4 p :=
    read_same _ _ (fun i low _ => plan.layout.kept i (by omega))
  have low (p : Nat) (below : p+4 ≤ v 2+184) :
      readLE (setup v m q) 4 p = readLE (storeLE (clear v m) 4 (v 2+180) q) 4 p :=
    read_same _ _ (fun i _ high => store_outside _ _ _ _ _ (by omega))
  refine ⟨?_,?_,?_⟩
  · rw [stored _ (by omega),low _ (by omega)]
    refine Eq.trans ?_ (read_store m 4 (v 2+176) 0 (by decide))
    exact read_same _ _ (fun i _ high => store_outside _ _ _ _ _ (by omega))
  · rw [stored _ (by omega),low _ (by omega),read_store _ _ _ _ fits]
  rw [stored _ (by omega),setup,read_store _ _ _ _ fits]

private theorem leftBound {stop : Nat} (endOf : stop ≤ input.size)
    (bits : Zstd.startBits (input.extract off stop) = some left) :
    off < stop ∧ left < 8*(stop-off) := by
  rw [startBits,markerBits] at bits
  split at bits
  · cases bits
  next valid =>
    let part := input.extract off stop
    have nz : Zstd.byteAt part (0+(part.size-1)) ≠ 0 := fun bad => valid (.inr bad)
    have width := (Nat.log2_lt nz).mpr
      (show Zstd.byteAt part (0+(part.size-1)) < 2^8 from UInt8.toNat_lt _)
    have n : part.size = stop-off := by
      unfold part
      rw [ByteArray.size_extract,Nat.min_eq_left endOf]
    have positive : part.size ≠ 0 := fun bad => valid (.inl bad)
    have eq : 8*(part.size-1)+(Zstd.byteAt part (0+(part.size-1))).log2 = left :=
      Option.some.inj bits
    omega

theorem Layout.read (layout : Layout v tree input slot off qs a ss b)
    (h : Input domain v m input) (idx : ss[i]? = some seg) :
    ∃ start stop left, off ≤ start ∧ start < stop ∧ stop ≤ input.size ∧
      Zstd.startBits (input.extract start stop) = some left ∧ left < 8*(stop-start) ∧
      seg = stream tree (input.extract start stop) left seg.available ∧
      (start ≠ 0 → seg.available = 0 → left = 0) ∧
      readLE b 8 (v 2+slot+16 * i) = v 12+start ∧
      readLE b 4 (v 2+slot+16 * i+8) = left := by
  induction layout generalizing i with
  | nil => simp at idx
  | @cons slot off stop left quota quotas a b ss lo hi bits empty next ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at idx
      subst seg
      obtain ⟨pos,small⟩ := leftBound hi bits
      have := h.top
      have := h.size
      refine ⟨off,stop,left,Nat.le_refl _,pos,hi,bits,small,rfl,empty,?_,?_⟩
      · have same : readLE b 8 (v 2+slot) = readLE (storeLE a 8 (v 2+slot) (v 12+off)) 8
            (v 2+slot) := by
          apply read_same
          intro p low high
          rw [next.kept p (.inl (by omega)),cursor,store_outside _ _ _ _ _ (by omega)]
        exact same.trans (read_store _ _ _ _ (by omega))
      have same : readLE b 4 (v 2+slot+8) =
          readLE (cursor v a slot off left) 4 (v 2+slot+8) :=
        read_same _ _ (fun p _ high => next.kept p (.inl (by omega)))
      exact same.trans (read_store _ _ _ _ (by omega))
    | succ i =>
      rw [List.getElem?_cons_succ] at idx
      obtain ⟨x,y,n,ge,lt,le,marker,small,source,zero,ptr,value⟩ := ih idx
      rw [show v 2+slot+16*(i+1) = v 2+(slot+16)+16 * i by omega]
      exact ⟨x,y,n,by omega,lt,le,marker,small,source,zero,ptr,value⟩

theorem Plan.slice (plan : Plan v m tree input four ss b)
    (h : Input domain v m input) {start stop : Nat} (fit : stop ≤ input.size)
    (inside : i < (input.extract start stop).size) :
    Mapped domain 1 (v 12+start + i) ∧
      readLE b 1 (v 12+start + i) = Zstd.byteAt (input.extract start stop) i := by
  have bound : start + i < input.size := by
    rw [ByteArray.size_extract] at inside
    omega
  rw [Nat.add_assoc,Zstd.byteAt,getElem?_pos (input.extract start stop) i inside,ByteArray.getElem_extract]
  have result := h.read plan.stable _ bound
  rw [Zstd.byteAt,getElem?_pos input (start + i) bound] at result
  exact result

open Verifier in
theorem installed {s : Cpu} {fuel : Nat} (tree : Zstd.Huffman)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+213) v m) (h : Input domain v m input)
    (flag : four = true ↔ v 19 ≠ 0) :
    match streams tree input (v 8) four with
    | none => Reject text domain s ZstdPC.block v m
    | some segments => ∃ k u b, Plan v m tree input four segments b ∧ Keep v u ∧
        Link.AtPC text domain s k (ZstdPC.block+130) u b := by
  have go : Result text domain s ZstdPC.block v m (initialRAM v m input four) := by
    cases four with
    | false => exact zstdSingle hit h (by simpa using flag)
    | true => exact zstdFour hit h (flag.mp rfl)
  cases parsed : streams tree input (v 8) four with
  | none =>
    rw [(wire_none v m tree input four).mp parsed] at go
    exact go
  | some ss =>
    obtain ⟨b,stored,plan⟩ := wire_some parsed m
    rw [stored] at go
    obtain ⟨_,k,u,keep,done⟩ := go
    exact ⟨k,u,b,plan,keep,done⟩

end

end Block.Streams

open Zstd.LiteralSource

variable {domain : Nat → Prop} {s : Cpu} {v w u t q r : Registers} {m a z d : RAM}
  {pc fuel : Nat} {body payload rest : List Byte} {tree : Zstd.Huffman}
  {input : ByteArray} {ss : List Segment}

theorem TreePacket.wireStreams (pkt : TreePacket domain v m w u t a body payload rest)
    (read : Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (sequenceBytes payload) =
      some (tree,input)) (installed : TreeInstalled domain v u t q
        (Block.codedRAM u (frameRAM v a)) z tree input) :
    Zstd.wireReadLiterals Zstd.bitRead (sequenceBytes body) (v 14) none =
      ((streams tree input (q 8) (q 19 != 0)).bind (drain .empty)).map
        (fun literals => (literals,some tree,sequenceBytes rest)) := by
  rw [pkt.literals,streams_eq,Zstd.decodeStream_eq,installed.header 8 (by decide),
    installed.header 19 (by decide)]
  simp only [codedLiterals,read,bind,Option.bind_some]
  cases Zstd.decodeHuffman Zstd.prepareTable (Zstd.decodeStream Zstd.scalar) tree input
    (t 8) (t 19 != 0) <;> rfl

theorem TreePacket.callers (pkt : TreePacket domain v m w u t a body payload rest)
    (h : DirectEntry domain v) (space : TreeStorage domain v m)
    (installed : TreeInstalled domain v u t q (Block.codedRAM u (frameRAM v a)) z tree input) :
    Block.Callers v u (frameRAM v a) z :=
  installed.mem.retain h space.above pkt.toCodedFrame
    (pkt.toCodedFrame.callers h (Block.codedRAM.scratch _ _))

open Block in
theorem TreePacket.sequenceEntry (pkt : TreePacket domain v m w u t a body payload rest)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m)
    (read : Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead (sequenceBytes payload) =
      some (tree,input))
    (installed : TreeInstalled domain v u t q (codedRAM u (frameRAM v a)) z tree input)
    (same : Streams.Keep q r) (stable : Streams.Stable q z d) :
    Sequences.Entry domain u r d (sequenceBytes rest) (t 9) (t 8) := by
  have len : (sequenceBytes rest).size = rest.length := by
    simp [sequenceBytes,ByteArray.size]
  have live : 0 < t 23 := by
    rw [pkt.payloadBytes.len]
    cases payload
    · rw [wireTreeEmpty] at read
      contradiction
    simp
  obtain ⟨start,stop⟩ := pkt.sizes.extent live
  have next := pkt.sizes.next
  have := pkt.sizes.data
  have := pkt.sizes.size
  have := pkt.input.range
  have endOf : t 9+rest.length = u 11+u 12 := by
    have left := pkt.sizes.len.symm.trans pkt.remaining
    unfold codedLeft at left
    unfold codedData at *
    omega
  have saved (i : Nat) (used : i ∈ [8,9,10,13,14,18,19]) : r i = t i := by
    refine (same i ?_).trans (installed.header i used)
    simp at used ⊢
    omega
  have tx : u 11+u 12 = v 11+v 12 := by
    have len := h.source.length
    rw [List.length_append] at len
    rw [pkt.call.data,pkt.layout.ptr,pkt.call.len,pkt.layout.len]
    omega
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := space.source
  have := pkt.input.top
  have := installed.stack
  have := pkt.call.sp
  have := pkt.call.state
  have := pkt.call.data.trans pkt.layout.ptr
  refine ⟨same.fixed installed.toFixed,(saved 10 (by decide)).trans pkt.sizes.state,
    (saved 13 (by decide)).trans pkt.sizes.out,(saved 14 (by decide)).trans pkt.sizes.limit,
    saved 8 (by decide),saved 9 (by decide),
    (saved 18 (by decide)).trans (pkt.remaining.trans len.symm),
    pkt.sizes.count.symm ▸ pkt.sizes.fits,pkt.call.limit.symm ▸ h.small,pkt.input.toStack,
    by omega,fun i lo hi => pkt.input.source i (by omega) (by omega),?_,?_⟩
  · intro i hi
    rw [stable _ (by omega),installed.mem _ (by omega) (by omega) (by omega) (by omega)]
    exact pkt.suffix i (by omega)
  exact fun i lo hi => h.localStack i (by omega) (by omega)

/-- A successful cursor setup leaves exactly the inputs for the
    sequence parser. Literal requests can be split across commands. -/
structure CodedSequences (domain : Nat → Prop) (v : Registers) (m : RAM)
    (w u t q r : Registers) (a z d : RAM) (body payload rest : List Byte)
    (tree : Zstd.Huffman) (input : ByteArray) (ss : List Segment) : Prop where
  packet : TreePacket domain v m w u t a body payload rest
  installed : TreeInstalled domain v u t q (Block.codedRAM u (frameRAM v a)) z tree input
  cursors : Block.Streams.Plan q z tree input (q 19 != 0) ss d
  entry : Block.Sequences.Entry domain u r d (sequenceBytes rest) (t 9) (t 8)
  count : remaining ss = t 8
  callers : Block.Callers v u (frameRAM v a) d
  wire : Zstd.wireReadLiterals Zstd.bitRead (sequenceBytes body) (v 14) none =
    (drain .empty ss).map (fun lits => (lits,some tree,sequenceBytes rest))

open Block in
theorem zstdCodedSequences {first : Byte} {tail : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (first::tail)) (kind : first.toNat%4 = 2)
    (space : TreeStorage domain v m) :
    Link.ThroughFills text domain (fun back =>
      (residentWire (v 14) (first::tail) = none ∧ DirectFailure domain v pc back) ∨
      ∃ w u t q r a z d payload rest tree input ss k,
        CodedSequences domain v m w u t q r a z d (first::tail) payload rest tree input ss ∧
        Link.AtPC text domain back k (ZstdPC.block+130) r d) s := by
  apply (zstdResidentTree entry ram link h kind space).map
  rintro back (fail | ⟨w,u,t,a,payload,rest,tree,input,q,z,k,pkt,read,installed,hit⟩)
  · exact .inl fail
  have wire := pkt.wireStreams read installed
  have hold := pkt.callers h.toDirectEntry space installed
  have setup := Streams.installed tree hit installed.input
    (four := q 19 != 0) (by simp)
  cases eq : streams tree input (q 8) (q 19 != 0) with
  | none =>
    rw [eq] at wire setup
    exact .inl ⟨wire_no_literals wire,
      pkt.toCodedFrame.streamReject h.toDirectEntry link installed.toFixed hold setup⟩
  | some ss =>
    rw [eq] at setup wire
    obtain ⟨steps,r,d,plan,same,go⟩ := setup
    have saved := pkt.toCodedFrame.keep h.toDirectEntry hold
      (plan.stable.above installed.toFixed)
    have fields := pkt.sequenceEntry h space read installed same plan.stable
    exact .inr ⟨w,u,t,q,r,a,z,d,payload,rest,tree,input,ss,steps,
      ⟨pkt,installed,plan,fields,plan.remaining.trans (installed.header 8 (by decide)),saved,wire⟩,
      go⟩

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {s : Cpu} {v w u t q r : Registers} {m a z d : RAM}
  {pc fuel : Nat} {body payload rest : List Byte} {tree : Zstd.Huffman}
  {input : ByteArray} {ss : List Segment}


open Block in
theorem CodedSequences.codeTable
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : DirectEntry domain v) (space : TreeStorage domain v m) :
    Emit.CodeTable domain d (u 10) (v 10) (Zstd.prepareTable tree.runs) tree.log := by
  have ctx := ready.packet.toCodedFrame
  obtain ⟨_,mapped,base,_⟩ := ctx.state h (codedRAM.scratch _ _)
  have := h.innerTop
  have := h.top
  have := h.fits 2
  have := ready.installed.stack
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.input.top
  have := space.above
  have log := ready.installed.hi
  have size : 2^tree.log ≤ 2048 := Nat.pow_le_pow_right (by decide) log
  apply Emit.CodeTable.same (m := z)
  · refine ⟨ready.installed.lo,log,by omega,space.top,mapped,?_,ready.installed.depth,?_,?_⟩
    · exact fun i lo hi => space.codes i lo (by omega)
    · refine (read_same _ _ ?_).trans base
      exact fun i lo hi => ready.installed.mem i (by omega) (by omega) (by omega) (by omega)
    intro i hi
    obtain ⟨c,get,_,width,bytes⟩ := ready.installed.table i hi
    rw [Zstd.prepareTable_entry]
    exact ⟨c,get,width,bytes⟩
  · exact fun i lo _ => ready.cursors.stable i (by omega)
  exact fun i lo _ => ready.cursors.stable i (by omega)

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000


open Zstd.LiteralSource
open WordEncoding (Byte)

variable {domain : Nat → Prop} {v w u t q r : Registers} {m a z d : RAM}
  {body payload rest : List Byte} {tree : Zstd.Huffman}
  {input : ByteArray} {ss : List Segment}

namespace Block.Streams

variable {four : Bool}

private theorem Plan.quota (plan : Plan q z tree input four ss d)
    (positive : 0 < q 8) (small : q 8 ≤ 131072) :
    let width := if four then (q 8+3)/4 else q 8
    Emit.quota ss = width ∧ 0 < width ∧ width < 2^31 ∧
    Emit.Fresh width (ss.tail.map Segment.available) := by
  have sizes := plan.layout.available
  cases ss with
  | nil => cases four <;> simp [quotas] at sizes
  | cons seg tail =>
    rw [List.map_cons] at sizes
    cases four <;> simp [quotas] at sizes <;>
      simp [Emit.quota,sizes,Emit.Fresh] <;> omega

theorem Plan.slots (plan : Plan q z tree input four ss d)
    (h : Input domain q z input) (positive : 0 < q 8)
    (extent : v 11 ≤ q 12 ∧ q 12 + input.size ≤ v 11+v 12) :
    Emit.Slots domain d (q 2+96) (v 11) (v 11+v 12) 0 tree ss := by
  intro i seg get
  obtain ⟨start,stop,left,off,lt,hi,_,small,eq,empty,ptr,value⟩ :=
    plan.layout.read h get
  have part : (input.extract start stop).size = stop-start := by
    rw [ByteArray.size_extract,Nat.min_eq_left hi]
  have valid : i < 4 := by
    have len := congrArg List.length plan.layout.available
    have idx := (List.getElem?_eq_some_iff.mp get).choose
    cases four <;> simp [quotas] at len <;> omega
  have := h.size
  refine ⟨q 12+start,input.extract start stop,left,
    ⟨by omega,?_,?_,by omega,by omega,?_,?_,by omega,by omega⟩,eq,?_⟩
  · rw [show q 2+96+16*(0 + i)+16 = q 2+112+16 * i by omega,ptr]
  · rw [show q 2+96+16*(0 + i)+24 = q 2+112+16 * i+8 by omega,value]
  · exact fun j l b => h.source j (by omega) (by omega)
  · intro j hj
    simpa [readLE] using (plan.slice h hi hj).2
  intro zero
  apply empty _ zero
  intro first
  cases four with
  | true => simp at off; omega
  | false =>
    have member : seg.available ∈ ss.map Segment.available :=
      List.mem_map_of_mem (List.mem_of_getElem? get)
    rw [plan.layout.available] at member
    simp [quotas] at member
    omega

end Block.Streams

theorem Emit.Slots.backed {ptr lo hi idx : Nat}
    (slots : Emit.Slots domain d ptr lo hi idx tree ss) : ∀ x ∈ ss, backed x := by
  intro x mem plain off eq
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,_,src,_⟩ := slots i x get
  rw [src] at eq
  contradiction

open Block in
private theorem CodedSequences.literalKind
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m) :
    readLE d 4 (sp u+104) = 2 := by
  have pkt := ready.packet
  have installed := ready.installed
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := space.above
  have := pkt.input.top
  have := pkt.call.sp
  have := pkt.call.state
  have := installed.stack
  obtain ⟨tag,_⟩ := codedRAM.fields pkt.input pkt.enough pkt.sizes.available
  refine Eq.trans (read_same _ _ ?_) (tag.trans pkt.kind)
  intro i lo hi
  exact (ready.cursors.stable i (by omega)).trans
    (installed.mem i (by omega) (by omega) (by omega) (by omega))

open Block in
/-- The checked cursor plan, literal descriptor and packed Huffman
    table furnish the initial queue for any split of the literal run. -/
theorem CodedSequences.queue
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m) :
    ∃ width, Emit.Queue domain d (sp u+96) (u 10) (v 10) (v 11) (v 11+v 12) tree 0 width ss := by
  have pkt := ready.packet
  have installed := ready.installed
  have positive : 0 < q 8 := by
    rw [installed.header 8 (by decide),pkt.sizes.count]
    exact pkt.sizes.positive
  have count := installed.input.count
  have := h.innerTop
  have := h.top
  have := h.fits 2
  have := h.dataAbove
  have := space.above
  have := pkt.input.top
  have := pkt.call.sp
  have := pkt.call.state
  have := installed.stack
  obtain ⟨_,size,_⟩ := codedRAM.fields pkt.input pkt.enough pkt.sizes.available
  have keep (i : Nat) (l : sp u+104 ≤ i) (b : i < sp u+112) :
      d i = codedRAM u (frameRAM v a) i :=
    (ready.cursors.stable i (by omega)).trans
      (installed.mem i (by omega) (by omega) (by omega) (by omega))
  have slots := ready.cursors.slots (v := v) installed.input positive installed.extent
  obtain ⟨idx,width,avail⟩ := ready.cursors.fields installed.input
  rw [installed.stack] at slots idx width avail
  obtain ⟨quota,live,small,fresh⟩ := ready.cursors.quota positive count
  refine ⟨_,⟨by omega,?_⟩,ready.codeTable h.toDirectEntry space,by omega,by omega,
    by omega,?_,?_,?_,idx,width,avail.trans quota.symm,?_,small,live,?_,fresh,slots⟩
  · exact fun i l b => pkt.input.mapped i (by omega) (by omega)
  · rw [h.source.length]; exact h.source.fits
  · exact .inl (ready.literalKind h space)
  · rw [ready.count,pkt.sizes.count]
    exact (read_same _ _ fun i l b => keep i (by omega) (by omega)).trans size
  · rw [ready.cursors.remaining]; omega
  exact fun _ => quota.symm ▸ live

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {s : Cpu} {v w u b : Registers} {m a z initial : RAM}
  {body : List Byte} {pc width idx room fuel spill src : Nat} {out : Zstd.Bytes}
  {tree : Zstd.Huffman} {ss : List Segment} {recent : Zstd.Recent}

private theorem prefixCoded {cmd : CommandView} {made : Zstd.Bytes}
    {final : RAM} {lit : ByteArray} (bytes : PrefixBytes v z out)
    (width : made.size = out.size+cmd.size)
    (wire : ∀ i, i < out.size+cmd.size → made[i]? =
      (out ++ lit.data)[Block.iterIndex out.size cmd i]?)
    (output : Block.CodedOutput v z final out.size cmd lit) :
    PrefixBytes v final made := by
  intro i hi
  rw [width] at hi
  rw [wire i hi,output i hi]
  split
  · next h => rw [Array.getElem?_append_left h,bytes _ h]
  rw [Array.getElem?_append_right (by omega)]
  rfl

private theorem afterCommand {A : RAM}
    (queue : Emit.Queue domain z (Block.sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree idx width ss)
    (keep : Block.CommandKept v u z A) (dataAbove : v 2 ≤ v 11) (above : v 2 ≤ v 10) :
    Emit.Queue domain A (Block.sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree idx width ss :=
  queue.same (fun i lo hi => keep.literals i (by omega) hi) keep.frame
    (fun i lo _ => keep.above i (by omega)) (fun i lo _ => keep.above i (by omega))

private theorem runCoded {input : ByteArray} {tables : Zstd.Tables} {states : Zstd.States}
    {left count : Nat} (ctx : LoopFrame domain v m w u a) (runs : Block.IterRuns)
    (h : LiteralEntry domain v m body) (link : v 1 = address pc)
    (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (apart : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13)
    (region : Block.Region domain u initial (v 10))
    (lo : v 11 ≤ u 11) (hi : u 11+u 12 ≤ v 11+v 12)
    (valid : tables.Valid) (size : input.size ≤ 131072)
    (indices : states.InRange tables) (bits : left ≤ 8 * input.size) (few : count ≤ 131072)
    (fit : out.size+remaining ss+room ≤ v 14) (positive : 0 < recent.first)
    (regs : Block.LoopRegs u b (v 10) room (projectSequence ⟨input,tables,states,left,count⟩))
    (mem : RestartSlots domain v u (frameRAM v a) z (projectSequence ⟨input,tables,states,left,count⟩)
      (distances recent) src 2 (remaining ss) out.size spill)
    (queue : Emit.Queue domain z (Block.sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree idx width ss)
    (bytes : PrefixBytes v z out)
    (hit : Link.AtPC text domain s fuel (Block.iterExit count) b z) :
    Link.ThroughMemory text domain (residentResult domain v pc
      (Zstd.Sequence.cursorLoop (v 14) input tables states left ss out room recent count)) s := by
  induction count generalizing states left ss out room recent s fuel b z spill idx with
  | zero =>
    have final := ctx.finishCoded (out := out) Emit.run h link space buffers apart (by omega)
      mem queue bytes regs hit
    change residentResult domain v pc
      (if left = 0 ∧ out.size+remaining ss = v 14 then
        (drain .empty ss).map fun last => out ++ last.data else none) s at final
    rw [Zstd.Sequence.cursorLoop]
    apply Link.ThroughMemory.done
    split at final <;> rename_i check
    · simp only [guard,if_pos check,bind,pure,Option.bind_some]
      cases eq : drain .empty ss <;> rw [eq] at final <;> exact final
    simp only [guard,if_neg check,bind,failure,Option.bind_none]
    exact final
  | succ k ih =>
    let stream : Zstd.SeqStream := ⟨input,tables,states,left,k+1⟩
    have bounds : (projectSequence stream).Bounds := ⟨indices.1,indices.2.1,indices.2.2,bits⟩
    have act := iterStep (stream := stream) ctx h.toDirectEntry h.outputAbove link region valid
      indices bounds size (Nat.succ_pos _) few fit positive regs mem bytes hit
    change iterResult domain v u (frameRAM v a) z stream out src 2 (remaining ss) room pc
      (Zstd.seqStep Zstd.seqOps Zstd.bitRead input tables states left (remaining ss) room recent k)
      s at act
    cases step : Zstd.seqStep Zstd.seqOps Zstd.bitRead input tables states left (remaining ss)
        room recent k with
    | none =>
      rw [step] at act
      rw [Zstd.Sequence.cursorLoop,step]
      exact .done act
    | some cmd =>
      rw [step,iterResult] at act
      have it := Zstd.Sequence.iteration valid indices step
      have := it.literals
      have := it.length
      by_cases far : out.size+cmd.step.literals < cmd.step.distance
      · rw [if_pos far] at act
        apply Link.ThroughMemory.done
        cases full : drain .empty ss with
        | none =>
          rw [Zstd.Sequence.cursorLoop_reject full]
          exact act
        | some buf =>
          obtain ⟨lit,rest,_,read,len,_⟩ := Zstd.Sequence.cursor_split queue.slots.backed it.literals full
          have bad : ¬Zstd.guarded none (out ++ lit.data) cmd.step.distance cmd.step.length := by
            intro impossible
            have le := impossible.2.1
            rw [Array.size_append,show lit.data.size = cmd.step.literals from len] at le
            omega
          simp only [Zstd.Sequence.cursorLoop,step,bind,Option.bind_some,read,
            Zstd.wireCopy,guard,if_neg bad,failure,Option.bind_none]
          exact act
      rw [if_neg far] at act
      obtain ⟨steps,r,A,copyRegs,slots,keep,prior,go⟩ := act
      have machine := ctx.iterCoded (q := projectSequence stream) runs h link space buffers apart
        region lo hi fit it.literals it.minimum it.length it.positive (Nat.le_of_not_lt far)
        copyRegs slots (afterCommand queue keep h.dataAbove space.above) go
      apply machine.bind
      intro back copied
      rw [Zstd.Sequence.cursorLoop,step]
      simp only [bind,Option.bind_some]
      cases read : copy .empty cmd.step.literals ss with
      | none =>
        change Block.CodedStep _ _ _ _ _ _ _ _ _ _ _ _ _ (copy .empty cmd.step.literals ss) _ at copied
        rw [read] at copied
        exact .done copied
      | some p =>
        obtain ⟨lit,rest⟩ := p
        change Block.CodedStep _ _ _ _ _ _ _ _ _ _ _ _ _ (copy .empty cmd.step.literals ss) _ at copied
        rw [read] at copied
        obtain ⟨k',j,final,nextIdx,again,newSlots,pending',appended,output,next⟩ := copied
        have width : (out ++ lit.data).size = out.size+cmd.step.literals := by
          rw [Array.size_append]
          have length := appended.size
          change lit.data.size = 0+cmd.step.literals at length
          omega
        obtain ⟨made,write,len,wire⟩ := Zstd.Sequence.resident_copy (out ++ lit.data)
          cmd.step.distance cmd.step.length it.positive (by omega)
        rw [Option.bind_some,write,Option.bind_some]
        rw [width,Nat.add_assoc] at len wire
        have outputBytes := prefixCoded (cmd := projectCommand cmd) prior len wire output
        rw [← show made.size = out.size+(projectCommand cmd).size from len] at newSlots
        have remainingEq := copy_remaining read
        have fit' : made.size + remaining rest + (room-cmd.step.length) ≤ v 14 := by omega
        exact ih it.states (Nat.le_trans it.left bits) (by omega) fit'
          (by rw [← it.distance]; exact it.positive) again newSlots pending' outputBytes next

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000


open Zstd.LiteralSource Block

variable {domain : Nat → Prop} {s : Cpu} {v w u t q r : Registers} {m a z d e : RAM}
  {body payload rest : List Byte} {tree : Zstd.Huffman}
  {input : ByteArray} {ss : List Segment} {width : Nat}

theorem CodedSequences.extent
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss) :
    u 11 ≤ t 9 ∧ t 9+(sequenceBytes rest).size = u 11+u 12 := by
  have len : (sequenceBytes rest).size = rest.length := by
    simp [sequenceBytes,ByteArray.size]
  have := ready.packet.enough
  have next := ready.packet.sizes.next
  have left := ready.packet.sizes.len.symm.trans ready.packet.remaining
  have room := ready.packet.sizes.available
  unfold codedLeft at left room
  unfold codedData at next
  omega

private theorem CodedSequences.span
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) :
    v 11 ≤ u 11 ∧ u 11+u 12 = v 11+v 12 := by
  have len := h.source.length
  rw [List.length_append] at len
  rw [ready.packet.call.data,ready.packet.layout.ptr,ready.packet.call.len,ready.packet.layout.len]
  omega

private theorem CodedSequences.outside
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (i : Nat) (free : i < sp u-320 ∨ u 2 ≤ i)
    (depth : i < u 10+8 ∨ u 10+12 ≤ i) (rows : i < v 10+5120 ∨ v 10+9216 ≤ i) :
    d i = frameRAM v a i := by
  have := ready.packet.input.top
  have := ready.installed.stack
  rw [ready.cursors.stable i (by omega),ready.installed.mem i (by omega) (by omega) depth rows,
    (codedRAM.scratch u _).outside ready.packet.input.space i (by omega)]

private theorem CodedSequences.fresh
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m) :
    readLE d 1 (u 10+36) = 0 := by
  have pkt := ready.packet
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := space.above
  have := pkt.call.sp
  have := pkt.call.state
  have := pkt.input.top
  have fresh : readLE (frameRAM v a) 1 (u 10+36) = 0 := by
    rw [pkt.call.state,noPreviousTable]
  refine (read_same _ _ ?_).trans fresh
  exact fun i lo hi => ready.outside i (by omega) (by omega) (by omega)

theorem CodedSequences.region
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m) :
    Region domain u d (v 10) := by
  have pkt := ready.packet
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := space.above
  have := pkt.call.sp
  have := pkt.call.state
  have := pkt.input.top
  obtain ⟨start,stop⟩ := ready.span h
  have := space.separate
  have := space.room
  have := space.below
  have rom : Link.Rodata domain dataAddress rodata (frameRAM v a) := by
    have call := pkt.call
    rw [pkt.origin] at call ⊢
    exact (space.toTablesStorage.first.first h (Nat.le_trans pkt.admitted h.small) call).rom
  refine ⟨pkt.input,by omega,fun i lo hi => space.stack i (by omega) (by omega),
    ⟨rom.mapped,?_⟩,by omega,by omega,fun i lo hi => h.localStack i (by omega) (by omega),
    ?_,by omega,space.table,space.dest,by omega,by omega⟩
  · intro i hi
    rw [ready.outside _ (by omega) (by omega) (by omega)]
    exact rom.bytes i hi
  have work : readLE (frameRAM v a) 8 (u 10) = v 10 := by
    rw [pkt.call.state,frameRAM.work h.toEntry]
  refine (read_same _ _ ?_).trans work
  exact fun i lo hi => ready.outside i (by omega) (by omega) (by omega)

theorem CodedSequences.queueAfter
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m)
    (queue : Emit.Queue domain d (sp u+96) (u 10) (v 10) (v 11) (v 11+v 12) tree 0 width ss)
    (keep : Sequences.Retained u (v 10) d e) :
    Emit.Queue domain e (sp u+96) (u 10) (v 10) (v 11) (v 11+v 12) tree 0 width ss := by
  have pkt := ready.packet
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := space.above
  have := pkt.call.sp
  have := pkt.call.state
  have := pkt.input.top
  have := space.separate
  apply queue.same
  all_goals intro i lo hi; apply keep <;> omega

theorem CodedSequences.returnAfter
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m)
    (keep : Sequences.Retained u (v 10) d e) :
    ReturnBytes v u (frameRAM v a) e := by
  have pkt := ready.packet
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := space.above
  have := pkt.call.sp
  have := pkt.call.state
  have := pkt.input.top
  constructor
  · intro i lo hi
    refine Eq.trans ?_ (ready.callers.saved i lo hi)
    apply keep <;> omega
  intro i used
  refine Eq.trans ?_ (ready.callers.outer i used)
  unfold live at used
  apply keep <;> omega

private theorem CodedSequences.after
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m)
    (keep : Sequences.Retained u (v 10) d e)
    (i : Nat) (above : u 10+24 ≤ i) (flag : i ≠ u 10+36)
    (away : i < v 10 ∨ v 10+9216 ≤ i) : e i = frameRAM v a i := by
  have pkt := ready.packet
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := space.above
  have := pkt.call.sp
  have := pkt.call.state
  have := pkt.input.top
  refine Eq.trans ?_ (ready.outside i (by omega) (by omega) (by omega))
  apply keep <;> omega

private theorem CodedSequences.outputAfter
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m)
    (keep : Sequences.Retained u (v 10) d e) :
    LoopOutput domain v u e 0 := by
  have pkt := ready.packet
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := space.above
  have := pkt.call.sp
  have := pkt.call.state
  have := pkt.input.top
  have := pkt.call.output
  have := h.fits 2
  refine ⟨by omega,fun i lo hi => h.mapped i (by omega) (by omega),?_,?_,?_,?_,?_⟩
  all_goals
    rw [pkt.call.output]
    apply Eq.trans (read_same (other := frameRAM v a) _ _ (fun i lo hi =>
      ready.after h space keep i (by omega) (by omega) (by omega)))
  · exact pkt.layout.dst
  · exact pkt.layout.pos
  · exact pkt.frame.size h.toDirectEntry
  · exact pkt.layout.tape
  exact pkt.layout.callback

theorem CodedSequences.restart {cmd : SequenceStart}
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) (space : TreeStorage domain v m)
    (queue : Emit.Queue domain d (sp u+96) (u 10) (v 10) (v 11) (v 11+v 12) tree 0 width ss)
    (states : StateSlots u (v 10) e cmd.input cmd.tables cmd.ll cmd.off cmd.ml)
    (keep : Sequences.Retained u (v 10) d e) :
    RestartSlots domain v u (frameRAM v a) e cmd (1,4,8) (readLE d 8 (sp u+96)) 2 (t 8) 0
      (readLE d 8 (sp u+40)) := by
  have pkt := ready.packet
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := space.above
  have := pkt.call.sp
  have := pkt.call.state
  have := pkt.input.top
  have := space.source
  have := space.dest
  have region := ready.region h space
  obtain ⟨start,stop⟩ := ready.span h
  obtain ⟨one,two,three⟩ := initialHistory v a
  have history : RecentAt domain e (u 10) 1 4 8 := by
    refine ⟨by omega,fun i lo hi => region.header i (by omega) (by omega),
      ?_,?_,?_,by decide,by decide,by decide⟩
    all_goals
      rw [pkt.call.state]
      apply Eq.trans (read_same (other := frameRAM v a) _ _ (fun i lo hi =>
        ready.after h space keep i (by omega) (by omega) (by omega)))
    · exact one
    · exact two
    exact three
  have fresh := ready.queueAfter h space queue keep
  refine ⟨ready.returnAfter h space keep,ready.outputAfter h space keep,states,history,?_,?_,
    ?_,fresh.count.trans ready.count,?_,⟨region.rom.mapped,?_⟩⟩
  · exact read_same _ _ (fun i lo hi => keep i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
  · exact read_same _ _ (fun i lo hi => keep i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
  · refine Eq.trans (read_same _ _ ?_) (ready.literalKind h space)
    intro i lo hi
    apply keep <;> omega
  · intro i hi
    exact ready.after h space keep _ (by omega) (by omega) (by omega)
  intro i hi
  have := region.below
  refine Eq.trans ?_ (region.rom.bytes i hi)
  apply keep <;> omega


private theorem projectCodedHeader (tail : ByteArray) (count limit : Nat) (fit : count ≤ limit) :
    (Zstd.seqHeader Zstd.seqOps Zstd.bitRead tail count limit Zstd.initialSeq).map
        (Option.map projectSequence) =
      (Sequences.header tail count limit).bind fun
      | none => some none
      | some (n,modes,bytes) => (readInitial sequenceTable modes bytes n).map some := by
  cases first : Zstd.le tail 0 1 with
  | none =>
    simp only [Sequences.header,Zstd.seqHeader,guard,if_pos fit,first,bind,pure,Option.bind_some]
    rfl
  | some head =>
    by_cases zero : head = 0
    · subst head
      simp only [Sequences.header,Zstd.seqHeader,guard,if_pos fit,first,bind,pure,
        Option.bind_some,↓reduceIte]
      split <;> rfl
    rw [seqHeader_parts _ _ _ _ first zero]
    have same : Sequences.introHeader tail (limit-count) = seqIntro tail (limit-count) := rfl
    simp only [Sequences.header,guard,if_pos fit,first,if_neg zero,same,bind,pure,Option.bind_some]
    cases seqIntro tail (limit-count) with
    | none => rfl
    | some triple =>
      obtain ⟨n,modes,bytes⟩ := triple
      rw [Option.bind_some,Option.bind_some,Option.bind_some,readInitial_eq]

variable {fuel pc : Nat}

private theorem CodedSequences.bad
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (h : LiteralEntry domain v m body) (link : v 1 = address pc)
    (fail : Sequences.Reject text domain s ZstdPC.block u d (sequenceBytes rest) (t 9)) :
    DirectFailure domain v pc s := by
  obtain ⟨k,b,A,fixed,mem,stop⟩ := fail
  have ctx := ready.packet.toCodedFrame
  have saved : Callers v u (frameRAM v a) A := by
    apply ctx.keep h.toDirectEntry ready.callers
    intro i lo
    rcases mem with rfl | rfl
    · rfl
    exact Sequences.advanced.outside _ _ _ _ _ (by omega)
  rcases stop with hit | ⟨zero,hit⟩
  · exact ctx.reject h.toDirectEntry link fixed saved hit
  exact ctx.returnZero h.toDirectEntry link fixed saved zero hit

/-- A decoded sequence prefix either reaches the public return or resumes
    the body with all tables, history and literal cursors initialized. -/
theorem CodedSequences.start
    (ready : CodedSequences domain v m w u t q r a z d body payload rest tree input ss)
    (runs : Emit.Runs)
    (h : LiteralEntry domain v m body) (link : v 1 = address pc)
    (space : TreeStorage domain v m) (buffers : ResidentBuffers v)
    (apart : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13)
    (queue : Emit.Queue domain d (sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree 0 width ss)
    (resume : ∀ {back k b A spill src} (st : Zstd.SeqStream),
      st.tables.Valid → st.input.size ≤ 131072 → st.states.InRange st.tables →
      st.left ≤ 8 * st.input.size → st.count ≤ 131072 →
      LoopRegs u b (v 10) (v 14-remaining ss) (projectSequence st) →
      RestartSlots domain v u (frameRAM v a) A (projectSequence st) (1,4,8) src 2
        (remaining ss) 0 spill →
      Emit.Queue domain A (sp u+96) (u 10) (v 10) (v 11) (v 11+v 12) tree 0 width ss →
      Link.AtPC text domain back k (iterExit st.count) b A →
      Link.ThroughMemory text domain (residentResult domain v pc
        (Zstd.Sequence.cursorLoop (v 14) st.input st.tables st.states st.left ss #[]
          (v 14-remaining ss) Zstd.initialSeq.recent st.count)) back)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+130) r d) :
    Link.ThroughMemory text domain (residentResult domain v pc
      (Zstd.Sequence.codedBlock (v 14) (sequenceBytes rest) ss)) s := by
  have entry := ready.entry
  rw [← ready.count] at entry
  have ctx := ready.packet.toCodedFrame.loopFrame
  have size : u 12 ≤ 131072 := by
    rw [ready.packet.call.len,ready.packet.layout.len]
    exact Nat.le_trans ready.packet.admitted h.small
  have fit := entry.within
  rw [ctx.call.limit] at fit
  have run := Sequences.zstdSequence hit entry
  rw [ctx.call.limit] at run
  have wire := projectCodedHeader (sequenceBytes rest) _ _ fit
  unfold Zstd.Sequence.codedBlock
  cases intro : Sequences.header (sequenceBytes rest) (remaining ss) (v 14) with
  | none =>
    rw [intro] at wire run
    have reject := Option.map_eq_none_iff.mp wire
    rw [reject]
    exact .done (ready.bad h link run)
  | some opt =>
    cases opt with
    | none =>
      rw [intro] at wire run
      obtain ⟨_,_,call,go⟩ := run
      have keep : Sequences.Retained u (v 10) d d := fun _ _ _ _ _ _ _ _ => rfl
      have final := ctx.emitCoded runs h link space.toTablesStorage buffers apart fit
        (ready.returnAfter h space keep) (ready.outputAfter h space keep) queue call go
      obtain ⟨result,decoded,empty⟩ := Option.map_eq_some_iff.mp wire
      rw [decoded,Option.map_eq_none_iff.mp empty]
      exact .done final
    | some triple =>
      obtain ⟨count,modes,bytes⟩ := triple
      rw [intro] at wire run
      obtain ⟨present,rfl,rfl,rfl,positive,_,_,_,_,call,go⟩ := run
      obtain ⟨lo,endPtr⟩ := ready.extent
      have tables := call.start entry (ready.region h space) lo endPtr present size
        (ready.fresh h space) sequenceTable_agrees go
      simp only [Option.bind_some] at wire
      cases decoded : Zstd.seqHeader Zstd.seqOps Zstd.bitRead (sequenceBytes rest)
          (remaining ss) (v 14) Zstd.initialSeq with
      | none =>
        rw [decoded,Option.map_none] at wire
        rw [Option.map_eq_none_iff.mp wire.symm] at tables
        apply tables.memory.map
        rintro back ⟨_,_,_,fixed,keep,failed⟩
        exact ctx.unwind h.toDirectEntry link fixed (ready.returnAfter h space keep) failed
      | some st =>
        cases st with
        | none =>
          rw [decoded,Option.map_some,Option.map_none] at wire
          obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp wire.symm
          contradiction
        | some st =>
          rw [decoded,Option.map_some,Option.map_some] at wire
          obtain ⟨_,found,eq⟩ := Option.map_eq_some_iff.mp wire.symm
          cases Option.some.inj eq
          rw [found] at tables
          obtain ⟨valid,indices⟩ := Zstd.Sequence.header_valid Zstd.initial_valid
            (by rwa [Zstd.wordRead_eq]) (input := sequenceBytes rest) (litCount := remaining ss)
            (limit := v 14) (s := st)
          apply tables.memory.bind
          rintro back ⟨bounds,num,small,k,b,A,regs,states,_,keep,next⟩
          rw [ctx.call.limit] at regs
          change st.count = _ at num
          have live : 0 < st.count := num.symm ▸ positive
          have count : st.count ≤ 131072 := by
            rw [num]
            exact Nat.le_trans (Nat.le_of_lt (Sequences.number.bound _)) (by decide)
          have pcLoop : iterExit st.count = ZstdPC.block+958 := if_neg (by omega)
          rw [← pcLoop] at next
          have mem := ready.restart (cmd := projectSequence st) h space queue states keep
          rw [← ready.count] at mem
          exact resume st valid small indices bounds.remaining count regs mem
            (ready.queueAfter h space queue keep) next


theorem zstdResidentCoded {first : Byte} {tail : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (first::tail)) (kind : first.toNat%4 = 2)
    (space : TreeStorage domain v m) (buffers : ResidentBuffers v)
    (apart : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13) :
    Link.ThroughMemory text domain (residentResult domain v pc
      (residentWire (v 14) (first::tail))) s := by
  apply (zstdCodedSequences entry ram link h kind space).memory.bind
  rintro back (⟨wire,fail⟩ | ⟨w,u,t,q,r,a,z,d,payload,rest,tree,input,ss,k,ready,hit⟩)
  · rw [wire]
    exact .done fail
  obtain ⟨width,queue⟩ := ready.queue h space
  rw [residentWire,if_pos ready.packet.admitted,Zstd.Sequence.wire_coded queue.slots.backed ready.wire]
  refine ready.start Emit.run h link space buffers apart queue ?_ hit
  intro back' fuel b A spill src st valid size indices bits few regs slots active go
  obtain ⟨lo,hi⟩ := ready.span h
  have fit := ready.entry.within
  rw [← ready.count,ready.packet.call.limit] at fit
  exact runCoded (out := #[]) (recent := Zstd.initialSeq.recent) (count := st.count)
    (states := st.states) (left := st.left) (input := st.input) (tables := st.tables)
    ready.packet.toCodedFrame.loopFrame (Emit.Inline.traverse Emit.Inline.part) h link
    space.toTablesStorage buffers apart (ready.region h space) lo (Nat.le_of_eq hi) valid size indices
    bits few (by simp; omega) (by decide) regs slots active (by simp [PrefixBytes]) go

end

noncomputable section

set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {pc : Nat} {tail : List Byte}

/-- At a matching size prefix, compare the complete resident call
    with the reference ABI. The block can start with any literal
    kind and need not contain a valid header, table or command. -/
theorem zstdResidentBody {first : Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (first::tail))
    (space : TreeStorage domain v m) (buffers : ResidentBuffers v)
    (apart : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13) :
    let input := sizeField (v 14) ++ first::tail
    Link.ThroughMemory text domain (residentResult domain v pc
      ((Zstd.Native.residentABI (some input) true true (v 14)).map List.toArray)) s := by
  dsimp only
  have run : Link.ThroughMemory text domain (residentResult domain v pc
      (residentWire (v 14) (first::tail))) s := by
    by_cases plain : first.toNat%4 ≤ 1
    · exact zstdResidentPlain entry ram link h space.toTablesStorage buffers plain
    by_cases coded : first.toNat%4 = 2
    · exact zstdResidentCoded entry ram link h coded space buffers apart
    have reuse : first.toNat%4 = 3 := by omega
    rw [wire_no_literals (wireNoTree first tail _ reuse)]
    exact (zstdDirectReuse entry ram link h reuse).memory
  rw [residentABI_body (Nat.pos_of_ne_zero h.size) h.small (by simp)]
  unfold residentWire at run
  split <;> rename_i ok
  · rw [if_pos ok] at run
    simpa only [Option.map_map,Function.comp_def,Array.toArray_toList,Option.map_id] using run
  rw [if_neg ok] at run
  exact run

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open WordEncoding (Byte)

/-- The public decoder needs these regions only after its pointer
    and capacity checks. The workspace includes all 2,048 Huffman
    entries even if the first tag turns out to select raw bytes. -/
structure ResidentMemory (domain : Nat → Prop) (v : Registers) (m : RAM)
    (input : List Byte) : Prop extends TreeStorage domain v m where
  bytes : Source domain v m input
  dataAbove : v 2 ≤ v 11
  outputAbove : v 2 ≤ v 13
  writable : Mapped domain (v 14) (v 13)
  endPtr : v 13+v 14 < 2^64
  inputAway : v 13+v 14 ≤ v 11 ∨ v 11+v 12 ≤ v 13
  workAway : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {input : List Byte} {pc : Nat}

theorem ResidentMemory.literal {body : List Byte}
    (mappings : ResidentMemory domain v m (sizeField (v 14) ++ body))
    (h : DirectEntry domain v) : LiteralEntry domain v m body := by
  have := mappings.room
  exact ⟨h,mappings.bytes,by omega,
    fun i lo hi => mappings.stack i (by omega) (by omega),mappings.dataAbove,
    mappings.outputAbove,Nat.le_of_lt mappings.endPtr,mappings.writable⟩

theorem ResidentMemory.buffers (mappings : ResidentMemory domain v m input) :
    ResidentBuffers v :=
  ⟨mappings.endPtr,mappings.inputAway,by have := mappings.workAway; omega⟩

/-- The rejected branches never consult the contents of the input,
    even when the declared length would not fit in addressable RAM. -/
private theorem residentGuard (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : Entry domain v)
    (room : 256 ≤ stack v) (localStack : Mapped domain 256 (inner v))
    (bad : v 10 = 0 ∨ v 11 = 0 ∨ v 13 = 0 ∨ v 14 = 0 ∨ 131072 < v 14)
    (input : List Byte) :
    Link.ThroughMemory text domain (residentResult domain v pc
      ((Zstd.Native.residentABI (if v 11 = 0 then none else some input)
        (decide (v 10 ≠ 0)) (decide (v 13 ≠ 0)) (v 14)).map List.toArray)) s := by
  have rejected : Zstd.Native.residentABI (if v 11 = 0 then none else some input)
      (decide (v 10 ≠ 0)) (decide (v 13 ≠ 0)) (v 14) = none := by
    rw [Zstd.Native.residentABI_eq, ← Zstd.Native.checked_eq]
    by_cases small : v 14 ≤ 131072
    · by_cases valid : v 10 ≠ 0 ∧ v 13 ≠ 0 ∧ v 14 ≠ 0
      · have null : v 11 = 0 := by omega
        simp [Zstd.Native.checked, guard, small, valid, null]
      simp [Zstd.Native.checked, guard, small, valid, failure]
    simp [guard, small]
  rw [rejected]
  exact (zstdResidentGuard entry ram link h room localStack bad).memory

open Zstd.Native in
private theorem residentABI_reject {cap : Nat} (small : cap ≤ 131072) (nz : cap ≠ 0)
    (bad : ¬ ResidentPrefix cap input) : residentABI (some input) true true cap = none := by
  have invalid : prefixResult 1 input ≠ cap :=
    mt (residentPrefix_iff small nz (by decide : 1 ≠ 0)).mp bad
  rw [residentABI_eq,← checked_eq]
  cases read : readPrefix input with
  | none => simp [guard,small,Zstd.Native.checked,nz,read]
  | some pref =>
    rw [prefixResult,if_neg (by decide),read] at invalid
    change pref.size ≠ cap at invalid
    simp [guard,small,Zstd.Native.checked,nz,read,invalid]
    exact fun _ _ => nofun


/-- Complete resident entry, with arbitrary input, capacities, null
    arguments and all four literal kinds. A failed call may have
    written a prefix of the output. -/
theorem zstdResidentABI
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : Entry domain v) (room : 256 ≤ stack v) (localStack : Mapped domain 256 (inner v))
    (memory : v 10 ≠ 0 → v 11 ≠ 0 → v 13 ≠ 0 → 0 < v 14 → v 14 ≤ 131072 →
      ResidentMemory domain v m input) :
    Libc.Finished domain v pc
      ((Zstd.Native.residentABI (if v 11 = 0 then none else some input)
        (decide (v 10 ≠ 0)) (decide (v 13 ≠ 0)) (v 14)).map List.toArray)
      (Libc.residentBytes v) s := by
  apply Libc.resident
  by_cases bad : v 10 = 0 ∨ v 11 = 0 ∨ v 13 = 0 ∨ v 14 = 0 ∨ 131072 < v 14
  · exact residentGuard entry ram link h room localStack bad input
  have call : DirectEntry domain v := ⟨h,room,localStack,by omega,by omega,by omega,by omega⟩
  have data : v 11 ≠ 0 := by omega
  have live := memory call.work data call.output (Nat.pos_of_ne_zero call.size) call.small
  rw [if_neg data,decide_eq_true call.work,decide_eq_true call.output]
  by_cases valid : ResidentPrefix (v 14) input
  · obtain ⟨first,tail,rfl,_⟩ := valid
    exact zstdResidentBody entry ram link (live.literal call) live.toTreeStorage
      live.buffers live.workAway
  rw [residentABI_reject call.small call.size valid]
  exact zstdResidentReject entry ram link call live.bytes valid

end

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Paged in
/-- The query accepts resident and paged inputs. On rejection it
    leaves all bytes outside its stack frame unchanged. -/
theorem zstdSizeABI {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {body : List Byte} {pc : Nat}
    (entry : Ready s v (ptr ZstdPC.size)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : SizeInput domain v m body) :
    let answer := Zstd.Native.sizeABI (if v 10 = 0 then none else some body) (v 12 != 0)
    ∃ t a, Preserved v t ∧ t 10 = (if answer.isSome then 1 else 0) ∧
      (∀ n, answer = some n → readLE a 8 (v 12) = n) ∧
      (∀ i, (i < Paged.sp v+8 ∨ v 2 ≤ i) → (answer = none ∨ i < v 12 ∨ v 12+8 ≤ i) →
        a i = m i) ∧ Link.AtPC Libc.linked domain s 101 pc t a := by
  intro answer
  have eq : query (v 10) (v 12) body = answer := query.entry _ _ _
  obtain ⟨stored,stable,t,saved,flag,back⟩ := zstdSize entry ram link h
  rw [eq] at stored stable flag
  exact ⟨t,_,saved,flag,stored,stable,Libc.hit back⟩

end

namespace Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem wireRead : ReadWeights := by
  intro domain u r a s fuel hit h fixed room stack above lo hi small
  obtain ⟨v,call,ready,entry⟩ := zstdWeightReader hit h fixed room stack above lo hi
  obtain ⟨_,run⟩ := Fse.read_fse_agrees ready.reader ready.storage entry call.link
    ready.nonnull ready.len ready.bytes (initial := Array.replicate 64 0) (by rw [call.max]; simp)
  rw [call.max,call.size] at run
  apply run.map
  intro back reply
  have output := (call.afterReader h fixed above lo hi reply).start h small
  obtain ⟨k,x,z,kept,done⟩ := output
  refine ⟨k,x,z,kept,?_⟩
  rw [show start = weightStart from rfl]
  cases parsed : weightStart (weightInput r a) with
  | none => rw [parsed] at done; exact done
  | some p =>
    obtain ⟨table,rest,left⟩ := p
    rw [parsed] at done
    obtain ⟨info,valid,more⟩ := done
    exact ⟨info,fun _ j => valid.start j,more⟩

theorem wireRanks : Ranks LastWeight.tree := by
  refine ⟨fun _ => rfl,fun hist ok => completeRanks hist ok,?_⟩
  intro ws x z work hist ok small written base i hi
  obtain ⟨c,get,_,width,cell⟩ := packedCell hist ok small written hi
  rw [base] at cell
  rw [Zstd.prepareTable_entry]
  exact ⟨c,get,width,cell⟩

open Zstd.LiteralSource

variable {domain : Nat → Prop} {s : Cpu} {u t r j : Registers} {m z a : RAM}
  {work pc : Nat} {tree : Zstd.Huffman} {input : ByteArray}
  {ss : List Segment} {four : Bool}

private theorem quota (plan : Streams.Plan r z tree input four ss a)
    (positive : 0 < r 8) (small : r 8 ≤ 131072) :
    let width := if four then (r 8+3)/4 else r 8
    Emit.quota ss = width ∧ 0 < width ∧ width < 2^31 ∧
    Emit.Fresh width (ss.tail.map Segment.available) := by
  have sizes := plan.layout.available
  cases ss with
  | nil => cases four <;> simp [Streams.quotas] at sizes
  | cons seg tail =>
    rw [List.map_cons] at sizes
    cases four <;> simp [Streams.quotas] at sizes <;>
      simp [Emit.quota,sizes,Emit.Fresh] <;> omega

theorem Installed.queue (installed : Installed domain u m work t r j z a tree)
    (ctx : Compressed domain u m work) (h : Header u m t)
    (ready : Ready domain u m work t r z tree)
    (plan : Streams.Plan r z tree (bytes m (r 12) (r 23)) four ss a) :
    ∃ width, Emit.Queue domain a (Block.sp u+96) (u 10) work (u 11) (u 11+u 12) tree 0 width ss := by
  have positive : 0 < r 8 := by
    rw [ready.fields 8 (by decide),h.count]
    exact h.positive
  have source := ready.input ctx h
  have := ctx.frame
  have := ctx.data
  have := ctx.above
  have := ctx.input.range
  have := ctx.input.top
  have := ready.stack
  have := h.bounds
  have := ready.beginAt
  have := ready.endsAt
  have := source.count
  have bounds : u 11 ≤ r 12 ∧ r 12+(bytes m (r 12) (r 23)).size ≤ u 11+u 12 := by
    rw [bytes.size]
    omega
  have slots := plan.slots (v := u) source positive bounds
  obtain ⟨idx,width,avail⟩ := plan.fields source
  rw [ready.stack] at slots idx width avail
  obtain ⟨quota,live,small,fresh⟩ := quota plan positive source.count
  refine ⟨_,⟨by omega,?_⟩,installed.table,by omega,by omega,by omega,ctx.input.range,
    ?_,?_,idx,width,avail.trans quota.symm,?_,small,live,?_,fresh,slots⟩
  · exact fun i l b => ctx.input.mapped i (by omega) (by omega)
  · have tag := installed.tag
    have coded := h.coded
    unfold kind at tag coded
    rw [show Block.sp u + 96 + 8 = Block.sp u+104 from rfl,tag]
    omega
  · rw [plan.remaining,ready.fields 8 (by decide)]
    exact installed.count
  · rw [plan.remaining]; omega
  exact fun _ => quota.symm ▸ live

theorem Ready.queue (ready : Ready domain u m work t r z tree)
    (ctx : Compressed domain u m work) (h : Header u m t)
    (done : Setup domain u m work pc t r z tree s) :
    match streams tree (bytes m (r 12) (r 23)) (r 8) (r 19 != 0) with
    | none => Rejected domain u m work pc s
    | some ss => ∃ k j a width, Installed domain u m work t r j z a tree ∧
        Emit.Queue domain a (Block.sp u+96) (u 10) work (u 11) (u 11+u 12) tree 0 width ss ∧
        Link.AtPC text domain s k (ZstdPC.block+130) j a := by
  have model : cursorRAM r z (bytes m (r 12) (r 23)) =
      Streams.initialRAM r z (bytes m (r 12) (r 23)) (r 19 != 0) := by
    by_cases one : r 19 = 0 <;> simp [cursorRAM,Streams.initialRAM,one]
  unfold Setup at done
  rw [model] at done
  cases result : streams tree (bytes m (r 12) (r 23)) (r 8) (r 19 != 0) with
  | none =>
    rw [(Streams.wire_none _ _ _ _ _).mp result] at done
    exact done
  | some ss =>
    obtain ⟨a,mem,plan⟩ := Streams.wire_some result z
    rw [mem] at done
    obtain ⟨k,j,installed,hit⟩ := done
    obtain ⟨width,queue⟩ := installed.queue ctx h ready plan
    exact ⟨_,_,_,width,installed,queue,hit⟩

end

end Paged.Coded

namespace Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}

open Zstd.LiteralSource

theorem setups : Setups := by
  intro domain u t r m z work pc s prior tree ctx h ready done agree
  have result := ready.queue ctx h done
  have eq : wire u m prior =
      ((streams tree (bytes m (r 12) (r 23)) (r 8) (r 19 != 0)).bind (drain .empty)).map
        (fun lit => (lit,some tree,bytes m (t 9) (t 18))) := by
    rw [agree,streams_eq,decode]
    simp only [bind,Option.bind_some]
    cases Zstd.decodeHuffman Zstd.prepareTable (Zstd.decodeStream Zstd.grouped)
      tree (bytes m (r 12) (r 23)) (r 8) (r 19 != 0) <;> rfl
  cases chosen : streams tree (bytes m (r 12) (r 23)) (r 8) (r 19 != 0) with
  | none =>
    rw [chosen] at result eq
    exact .inl ⟨eq,result⟩
  | some ss =>
    rw [chosen] at result eq
    obtain ⟨_,_,_,_,found,queue,path⟩ := result
    exact installed h found queue eq path

theorem run (ctx : Compressed domain u m work) (hit : Link.AtPC text domain s fuel ZstdPC.block u m)
    (link : u 1 = address pc) (prev : Coded.Previous domain u m work prior) :
    Link.ThroughFills text domain (Outcome domain u m work pc prior) s :=
  entry setups weightStart.readWeights Coded.wireRead Coded.wireRanks ctx hit link prev

end

end Paged.Header

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open WordEncoding (Byte)

theorem Paged.compressedBlocks {domain : Nat → Prop} {mode : Paged.Mode} {v : Registers}
    {m : RAM} {body : List Byte} : Paged.Executes domain mode v m body :=
  Paged.Header.execute Paged.Header.run sequenceTable_agrees

variable {domain : Nat → Prop} {s : Cpu} {m : RAM} {v : Registers}
  {pc : Nat} {body : List Byte}

open Zstd.Native in
private theorem pagedResponse (mode : Paged.Mode) (v : Registers) (body : List Byte)
    (r : Zstd.Result) : Paged.response mode v body = some r ↔
    mode.Admit v ∧ ∃ p, specification (if v 11 = 0 then none else some body)
      (decide (v 10 ≠ 0)) (decide (v 13 ≠ 0)) (v 14) = some (p,r) := by
  have width {p} (admitted : readPrefix body = some p) (done : Zstd.payload Zstd.wire p = some r) :
      r.output.size = p.size :=
    (Zstd.payload_complete (readPrefix_eq body ▸ admitted)
      (by rw [Zstd.executable_eq]; exact done)).1
  constructor
  · intro ok
    rw [Paged.response] at ok
    split at ok
    case isFalse => contradiction
    rename_i good
    obtain ⟨accepted,work,dst,cap⟩ := good
    obtain ⟨p,parse,done⟩ := Option.bind_eq_some_iff.mp ok
    have nz := (Paged.Decode.packet accepted.1 cap).1
    rw [prefixResult,if_neg nz,parse] at cap
    change p.size = v 14 at cap
    refine ⟨accepted,p,?_⟩
    simp [specification,nz,work,dst,guard,← readPrefix_eq,parse,done,width parse done,cap]
  rintro ⟨accepted,p,ok⟩
  by_cases null : v 11 = 0
  · simp [specification,null] at ok
  simp [specification,null,guard,← readPrefix_eq,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨work,dst⟩,q,parse,decoded,done,size,rfl,rfl⟩ := ok
  have good : Paged.Decode.Admitted mode v body := by
    refine ⟨accepted,work,dst,?_⟩
    rw [prefixResult,if_neg null,parse]
    exact (width parse done).symm.trans size
  rw [Paged.response,if_pos good,parse,Option.bind_some]
  exact done

/-- The linked paged decoder returns the reference status. On success
    the final slot buffer and each enabled visitor snapshot agree with
    the logical output. Earlier deliveries can survive rejection.
    A non-null host visitor must lie beyond the entire linked image. -/
theorem zstdPagedABI (entry : Ready s v (ptr ZstdPC.paged)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : Paged.Memory domain .visit v m body)
    (external : v 15 ≠ 0 → origin + Libc.linked.length ≤ v 15) :
    Libc.PageRuns domain v pc
      (Zstd.Native.pagedABI (if v 11 = 0 then none else some body)
        (decide (v 10 ≠ 0)) (decide (v 13 ≠ 0)) (v 14) (Paged.Decode.seedBytes v m))
      (Libc.delivered v m body) s := by
  apply Libc.paged external
  have proof := Paged.visit entry ram link h Paged.compressedBlocks
  refine Eq.mp (congrArg (fun value =>
    Paged.ThroughPages domain (v 15) (v 16) (Paged.VisitResult domain v m pc body value) s) ?_) proof
  apply Option.ext
  intro bytes
  simp [Zstd.Native.pagedABI_eq,guard,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    pagedResponse,Paged.Mode.Admit,Paged.Capacity]
  constructor
  · rintro ⟨r,⟨cap,p,parse⟩,rfl⟩
    exact ⟨cap,p,r,parse,rfl⟩
  rintro ⟨cap,p,r,parse,rfl⟩
  exact ⟨r,⟨cap,p,parse⟩,rfl⟩

/-- The linked planner returns the reference status and, on success,
    the exact little-endian last-use table. No visitor is called. -/
theorem zstdPlanABI (entry : Ready s v (ptr ZstdPC.plan)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : Paged.Memory domain .plan v m body) :
    Libc.Finished domain v pc
      (Zstd.Native.planABI (if v 11 = 0 then none else some body)
        (decide (v 10 ≠ 0)) (decide (v 13 ≠ 0)) (decide (v 15 ≠ 0)) (v 14))
      (Libc.lastUses v) s := by
  apply Libc.planner
  have proof := Paged.plan entry ram link h Paged.compressedBlocks
  refine Eq.mp (congrArg (fun value =>
    Link.ThroughMemory text domain (Paged.PlanResult domain v pc value) s) ?_) proof
  apply Option.ext
  intro values
  simp [Zstd.Native.planABI_eq,guard,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    pagedResponse,Paged.Mode.Admit,Paged.Capacity,Paged.pages]
  constructor
  · rintro ⟨r,⟨⟨cap,table⟩,p,parse⟩,rfl⟩
    exact ⟨⟨table,cap⟩,p,r,parse,rfl⟩
  rintro ⟨⟨table,cap⟩,p,r,parse,rfl⟩
  exact ⟨r,⟨⟨cap,table⟩,p,parse⟩,rfl⟩
end

end ZstdOp

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
