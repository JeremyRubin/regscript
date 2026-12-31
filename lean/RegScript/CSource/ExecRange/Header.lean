import RegScript.CSource.ExecRange.State
import RegScript.ReleasePartitions

namespace RegScript.CSource.ExecRange
open ReleaseExecHeader Driver ReleaseControl

/-- A header reader only has to agree at the live frames reached
after preflight. Agreement includes execution failures. -/
def OnFrame (decode : FrameReader) (e : Effects σ) (call : Invoke σ) (d : Directory)
    (defn : Option Nat) (outer : List Nat) (wire : Bytes) (read : Transition σ) : Prop :=
  ∀ a h tail f, (ScanEngine.window a).Live wire 4000000 →
    (ScanEngine.window a).unread wire = h :: tail →
    decode d defn a.loops.toNat h tail = some f →
    ∀ ords, activeOrds outer a = some ords → a.pos ≠ a.limit →
      stepWith read a =
        some (match (ReleaseReplay.enter e call ords (a.depth-a.loops).toNat a.pos.toNat h
            a.payload f).bind (materialize a tail f) with
          | none => (.invalid,a)
          | some t => (.more,t))

theorem standard (e : Effects σ) (call : Invoke σ) (d : Directory) (defn : Option Nat)
    (outer : List Nat) (wire : Bytes) :
    OnFrame frame e call d defn outer wire (header e call d defn outer wire) := by
  intro a h tail f live bytes read ords active inside
  have obs := step_on_header e call d defn outer ords wire a inside active live (by decide) h tail bytes
  simp only [read,bind,Option.bind_some] at obs
  rw [show stepWith _ a = _ from obs]
  cases (ReleaseReplay.enter e call ords (a.depth-a.loops).toNat a.pos.toNat h
    a.payload f).bind (materialize a tail f) <;> rfl

/-- The unread interval is the exact immutable argument slice observed
by the header helper. Malformed operands and failed VM effects return INVALID. -/
theorem headerAt {decode : FrameReader} (e : Effects σ) (call : Invoke σ) (d : Directory) (defn : Option Nat)
    (outer ords : List Nat) (ifs pos limit : Nat) (wire tail : Bytes) (h : UInt8) (a : Machine σ)
    (at_ : At outer ords ifs pos limit a) (room : pos < limit) (bound : limit ≤ wire.length)
    (size : wire.length ≤ 4000000) (window : Native.rangeBytes wire pos limit = h::tail)
    (f : Frame) (read : decode d defn ords.length h tail = some f)
    {reader : Transition σ} (agree : OnFrame decode e call d defn outer wire reader) :
    stepWith reader a =
      some (match (ReleaseReplay.enter e call ords ifs pos h a.payload f).bind (materialize a tail f) with
      | none => (.invalid,a)
      | some t => (.more,t)) := by
  have unequal : a.pos ≠ a.limit := by
    intro eq
    have eq := congrArg UInt64.toNat eq
    rw [at_.pc, at_.endPC] at eq; omega
  have cond : (a.depth-a.loops).toNat = ifs := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, at_.repeatDepth, at_.depth]; omega),
      at_.depth, at_.repeatDepth]; omega
  let r := ScanEngine.window a
  have live : r.Live wire 4000000 := by
    refine ⟨?_,?_,?_,by simp [r, ScanEngine.window]⟩ <;>
      dsimp [r, ScanEngine.window] <;> simp only [at_.pc, at_.endPC] <;> omega
  have bytes : r.unread wire = h::tail := by
    rw [show r = ScanEngine.window a from rfl, ScanEngine.window_eq, at_.pc, at_.endPC, window]
  have same := agree a h tail f live bytes (by rw [at_.repeatDepth]; exact read) ords at_.active unequal
  rwa [cond,at_.pc] at same

/-- An opaque atom advances the reader across its entire operand span and
preserves active frame metadata and the caller's scratch. -/
theorem advance (step : Transition σ) (a : Machine σ) (u : σ) (width pos : Nat)
    (pc : a.pos.toNat = pos) (small : pos+width < 2^64)
    (move : step a = some (.more,{a with pos := a.pos+width.toUInt64, payload := u})) :
    Result step a (pos+width) (some u) := by
  let b := {a with pos := a.pos+width.toUInt64, payload := u}
  refine ⟨b, .more move (.done b), ?_, ?_, rfl⟩
  · simp only [b, UInt64.toNat_add, pc, UInt64.toNat_ofNat_of_lt' (show width < 2^64 by omega), Nat.mod_eq_of_lt small]
  · exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl, fun _ _ => rfl⟩

def actionFits : Frame → ReleaseReplay.Action σ → Prop
  | .special .., .atom _ | .ordinary (.op ..), .atom _ => True
  | .ordinary (.loop ..), .loop _ | .ordinary (.branch ..), .branch .. => True
  | _, _ => False

theorem enter_fits (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs pos : Nat)
    (h : UInt8) (s : σ) (f : Frame) (act : ReleaseReplay.Action σ)
    (out : ReleaseReplay.enter e call ords ifs pos h s f = some act) : actionFits f act := by
  unfold ReleaseReplay.enter at out
  cases budget : e.debit 1 s with
  | none => rw [budget] at out; cases out
  | some paid =>
    rw [budget] at out
    dsimp only [bind, Option.bind_some] at out
    cases f with
    | special atom rest =>
      simp [Option.bind_eq_some_iff] at out
      obtain ⟨v,_,rfl⟩ := out; trivial
    | ordinary f =>
      cases f with
      | success => cases out
      | op args rest =>
        simp [Option.bind_eq_some_iff] at out
        obtain ⟨v,_,rfl⟩ := out; trivial
      | loop last body rest =>
        simp [Option.bind_eq_some_iff] at out
        obtain ⟨_,_,v,_,rfl⟩ := out; trivial
      | branch sel n yes no rest =>
        simp only [Option.bind_eq_some_iff] at out
        obtain ⟨⟨value,u⟩,_,out⟩ := out
        dsimp only at out
        obtain ⟨_,_,done_⟩ := out
        cases done_; trivial

end RegScript.CSource.ExecRange
