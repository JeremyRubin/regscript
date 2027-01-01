import WalkPolicyCall
import WalkReduction
import WalkOperandSwitch

/-! The packed policy handler reads a kind byte into the walker frame
  and saves the reader, machine and visitation mode around rs_byte. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Selector

def args (op : Alu) (w : Registers) (slot : Nat) :=
  let t := put w 9 (op.plus (w 13) 0)
  let t := put t 11 (op.plus (w 2) slot)
  put (put t 18 (op.plus (w 12) 0)) 10 (op.plus (w 12) 0)

structure Code (code : List Insn) (start byte site slot : Nat) : Prop where
  setup : ∀ op w, runSegment code op 6 site w =
    runSegment code op 2 (site+4) (args op w slot)
  call : Replay.callTarget code (site+4) = some (address byte)
  test : ∀ w, runSegment code rv 1 (site+6) w =
    if w 10 = 0 then .tail (address (start+144)) w else .tail (address (site+7)) w

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc p len site slot : Nat) (b : UInt8) (m : RAM) : List UInt8 → Prop
  | [] => OperandStep text domain s v pc p len m none
  | kind::rest => ∃ cost w a, Frame domain v pc w a ∧ Outside v a m ∧
      OperandReader (v 12) p len a rest ∧ readLE a 1 (base v+slot) = kind.toNat ∧
      w 9 = lo b ∧ w 8 = v 11 ∧ w 19 = v 10 ∧ w 18 = v 12 ∧
      Link.AtPC text domain s cost (site+7) w a

variable {domain : Nat → Prop} {v w u : Registers}
  {pc p len start policy byte compact take site addr fuel : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {b : UInt8} {d pos slot : Nat} {wire : List UInt8}

theorem Code.read (code : Code (loadLinked text 0) start byte site slot)
    (leaf : Link.Leaf text byte rsByteBytes) (exit_ : ScanExit text start)
    (hit : Link.AtPC text domain s fuel site w a) (frame : Frame domain v pc w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (low : slot < 56)
    (dst : w 13 = lo b) (mode : w 8 = v 11) (rd : w 12 = v 12) (machine : w 19 = v 10) :
    Result text domain s v pc p len site slot b m bs := by
  have setup := code.setup rv w
  rw [Replay.direct_call code.call] at setup
  have call := hit.then_tail leaf.toImage (by decide) setup
  let t := put (args rv w slot) 1 (address (site+6))
  have ready : Frame domain v pc t a := by
    unfold t args
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have dest : rv.plus (w 13) 0 = lo b := by
    rw [dst]; exact Nat.mod_eq_of_lt ((show ∀ j : Fin 256, lo (UInt8.ofFin j) < 2^64 by decide +kernel) b.toFin)
  have reader : rv.plus (w 12) 0 = v 12 := by
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have out : rv.plus (w 2) slot = base v+slot := by
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨u, abi, live, status, back, suffix⟩ := ready.byte leaf call (next := site+6) rfl
    reader out low h input
  have test := code.test u
  have away := same.local (bs := bs) h low
  cases bs with
  | nil =>
    have zero : u 10 = 0 := status
    rw [if_pos zero] at test
    have result := exit_.packed (back.then_tail leaf.toImage (by decide) test) live
    rw [zero] at result
    exact ⟨_, away, result⟩
  | cons kind rest =>
    have one : u 10 = 1 := status
    rw [if_neg (by omega)] at test
    exact ⟨_, u, _, live, away, suffix, localByte.value, (abi 9 rfl).trans dest,
      (abi 8 rfl).trans mode, (abi 19 rfl).trans machine, (abi 18 rfl).trans reader,
      back.then_tail leaf.toImage (by decide) test⟩

theorem Code.enter (code : Code (loadLinked text 0) start byte (start+245) slot)
    (headers : Headers text bytes addr start)
    (sites : PolicySites text bytes addr start policy byte compact take)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 11)
    (low : slot < 56) :
    Result text domain s v pc p len (start+245) slot b m bs := by
  have ne : b ≠ 0x50 := (no_control (b := b) (by rw [family]; decide)).1
  have ff : b ≠ 0xcf := no_cf (b := b) (by rw [family]; decide)
  have ordinary := no_extended (b := b) (by rw [family]; decide) ff
  have packed : handler b = 245 := by rw [handler, if_neg ne, if_neg ordinary, family]; rfl
  have normal : Pending b := by unfold Pending; rw [packed]; decide
  obtain ⟨_, w, keep, frame, hit⟩ := headers.scan entry ram h input scan normal
    ⟨rom.toRodata, rom.protectedTable⟩
  rw [packed] at hit
  obtain ⟨mode, rd, _, dst, machine, _⟩ := keep.fields h ne ordinary
  exact code.read sites.scanner.curve.leaf sites.exit_ hit frame h (h.afterHeader input)
    h.consumedOutside low dst mode rd machine

end Selector

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
