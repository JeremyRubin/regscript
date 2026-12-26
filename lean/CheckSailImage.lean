import RegScript.RVProofs
import RegScript.CSource.Witness.Tests
import RegScript.Zstd.Header.Table
import RegScript.ZstdFseState
import RegScript.ZstdSequences
import ReleaseImage

/-! Load the standalone Sail checks with the Lake verifier modules first.
Compare the imported C control guard and Zstd FSE reader with the linked
image. Check all first sequence table modes from the direct decoder entry. -/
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

/-- The first table request in seqHeader, with the initial empty history.
    Drop only the proof fields on SeqTable. -/
def literalLengthTable (input : ByteArray) (mode : Nat) :=
  (Zstd.seqTable Zstd.seqOps Zstd.bitRead input mode 36 9 6 Zstd.Wire.llDefault none).map
    fun (table,rest) => (table.toTable,rest)

private theorem llPredefined (input : ByteArray) {table : Zstd.Table}
    (built : Zstd.wireBuildFse 6 Zstd.Wire.llDefault = some table) :
    literalLengthTable input 0 = some (table,input) := by
  rw [← Zstd.buildFse_eq] at built
  simp only [literalLengthTable,Zstd.seqTable,Zstd.seqOps,Zstd.seqBuild,Zstd.buildChecked,
    Option.attach_eq_some (Zstd.buildFse _ _) ⟨table,built⟩,bind,pure,Option.bind_some]
  rfl

private theorem llCompressed (input : ByteArray) :
    literalLengthTable input 2 = Zstd.wireReadFse Zstd.bitRead input 9 36 := by
  rw [← Zstd.readFse_eq]
  cases eq : Zstd.readFse Zstd.bitRead input 9 36 with
  | none =>
    simp only [literalLengthTable,Zstd.seqTable,Zstd.seqOps,Zstd.seqCustom,Zstd.customChecked,
      Option.attach_eq_none_iff.mpr eq,bind,Option.bind_none]
    rfl
  | some pair =>
    obtain ⟨table,rest⟩ := pair
    simp only [literalLengthTable,Zstd.seqTable,Zstd.seqOps,Zstd.seqCustom,Zstd.customChecked,
      Option.attach_eq_some (Zstd.readFse _ _ _ _) ⟨(table,rest),eq⟩,bind,pure,Option.bind_some]
    rfl

private theorem llSingle (u : Registers) (a : RAM) :
    let input := Block.llInput u a
    let sym := Block.llSymbol u a
    literalLengthTable input 1 =
      if input.size = 0 ∨ 36 ≤ sym then none
      else some (⟨0, #[⟨0,sym,0⟩]⟩,input.extract 1 input.size) := by
  dsimp only
  by_cases empty : (Block.llInput u a).size = 0
  · have read : Zstd.le (Block.llInput u a) 0 1 = none := by
      rw [Zstd.le,guard,if_neg (by omega)]
      rfl
    simp [literalLengthTable,Zstd.seqTable,read,empty]
  have byte : Zstd.byteAt (Block.llInput u a) 0 = Block.llSymbol u a := by
    rw [Block.llInput.byte u a 0 (by omega),Block.llSymbol,readLE]
    simp [readLE]
  have read : Zstd.le (Block.llInput u a) 0 1 = some (Block.llSymbol u a) := by
    simp [Zstd.le,Zstd.little,guard,byte,show 1 ≤ (Block.llInput u a).size by omega]
  by_cases high : 36 ≤ Block.llSymbol u a
  · simp [literalLengthTable,Zstd.seqTable,read,guard,high,Nat.not_lt.mpr high]
  simp [literalLengthTable,Zstd.seqTable,read,guard,high,empty,Nat.lt_of_not_ge high,
    Zstd.rleTable]

private theorem DirectFirst.agrees {domain : Nat → Prop} {v w u t : Registers} {m a : RAM}
    {s : Cpu} {pc : Nat} (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (hit : Link.AtPC text domain s 240 8697 t (Block.tableRAM u (frameRAM v a))) :
    let mode := Block.modeByte u (frameRAM v a)/64
    let input := Block.llInput u (frameRAM v a)
    Link.ThroughFills text domain (DirectFseResult domain v m pc (literalLengthTable input mode)) s := by
  intro mode input
  have small : mode < 4 := by
    have : Block.modeByte u (frameRAM v a) < 256 := read_fits _ 1 _
    unfold mode
    omega
  have cases : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  rcases cases with zero | single | custom | repeatMode
  · obtain ⟨table,built,reply⟩ := ctx.predefined h pc hit zero
    rw [zero,llPredefined input built]
    exact .done reply
  · rw [single,llSingle]
    exact .done (ctx.symbol h link hit single)
  · rw [custom,llCompressed]
    let initial := Array.ofFn fun i : Fin 512 =>
      readLE (Block.tableRAM u (frameRAM v a)) 1 (v 10 + 4 * i.val + 2)
    obtain ⟨_,run⟩ := Block.first_fse_agrees hit ctx.input ctx.call.link ctx.first
      custom ctx.present ctx.layout.space (initial := initial) (by simp [initial])
      ctx.layout.rom ctx.layout.away
    unfold input
    generalize Zstd.wireReadFse Zstd.bitRead (Block.llInput u (frameRAM v a)) 9 36 = decoded
      at run ⊢
    exact run.map fun _ reply => ctx.finish h link reply
  rw [repeatMode,show literalLengthTable input 3 = none from rfl]
  exact .done (ctx.repeatMode h link hit repeatMode)

private theorem modePresent {room : Nat} {head : Byte} {tail : List Byte}
    (ok : ¬Block.badSequence room head tail) :
    ∃ mode, tail[Block.directExtra head]? = some mode := by
  unfold Block.badSequence at ok
  unfold Block.directExtra
  by_cases short : head.toNat < 128
  · rw [if_pos short] at ok ⊢
    match tail with
    | [] => exact False.elim (ok trivial)
    | mode::_ => exact ⟨mode,rfl⟩
  rw [if_neg short] at ok ⊢
  by_cases wide : head.toNat = 255
  · rw [if_pos wide] at ok ⊢
    match tail with
    | [] | [_] | [_,_] => exact False.elim (ok trivial)
    | _::_::mode::_ => exact ⟨mode,rfl⟩
  rw [if_neg wide] at ok ⊢
  match tail with
  | [] | [_] => exact False.elim (ok trivial)
  | _::mode::_ => exact ⟨mode,rfl⟩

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
        literalLengthTable (Block.directTail head tail) (mode.toNat/64)
    Link.ThroughFills text domain (DirectFseResult domain v m pc decoded) s := by
  intro body
  dsimp only
  split
  · next bad =>
    rcases bad with large | malformed
    · have invalid : prefixResult (v 11) (sizeField (v 14) ++ body) ≠ v 14 := by
        have := h.space
        have := h.dataAbove
        have := h.size
        rw [(sizeField.shape h.small).result h.small (by omega) (by omega), if_neg (by omega)]
        omega
      apply (zstdMismatch entry ram link h.toDirectEntry h.source invalid).map
      rintro back ⟨_,r,_,kept,status,done⟩
      exact ⟨_,r,_,kept,status,done⟩
    apply (zstdMalformedSequence entry ram link h plain fits payload many malformed).map
    rintro back ⟨r,z,kept,status,done⟩
    exact ⟨_,r,z,kept,status,done⟩
  next good =>
    have size : body.length ≤ v 14 := by omega
    have valid : ¬Block.badSequence (v 14-n) head tail := mt Or.inr good
    obtain ⟨mode,present⟩ := modePresent valid
    rw [present,Option.bind_some]
    apply Link.ThroughFills.bind (zstdToFirst entry ram h space plain fits payload many
      present size valid)
    rintro back ⟨w,u,t,a,ctx,byte,suffix,hit⟩
    rw [← suffix,← byte]
    exact ctx.agrees h.toDirectEntry link hit

end ZstdOp

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
