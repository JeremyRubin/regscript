import RegScript.CSourceLayoutStack
import RegScript.CSourceExecuteControlWire

namespace RegScript.CSource.LayoutPass
open Driver Step Native Wire

private def countHeader (s : Step.State μ) (loop : Bool) : Step.Layout :=
  {s.layout with
    result := if s.pos.toUInt32 = s.layout.offset then s.layout.next else s.layout.result
    next := if loop then s.layout.next else s.layout.next + 1}

private def record (l : Step.Layout) (j : Fin 4) (n : UInt8) : Step.Layout :=
  {l with
    start := fun k => if k = j then some l.next else l.start k
    count := fun k => if k = j then some n else l.count k}

/-- At a continuing layout header the same scan frame is pushed as in the
initial scan. The repeat base is saved before any body opcode is counted. -/
def header (wire : Bytes) (mode : Mode) (c : Step.State μ) : Option (Status × Step.State μ) := do
  let (tag, u) ← ScanPass.header wire mode c
  if tag ≠ .complete then return (tag,u)
  match ScanHeader.decode wire (ScanPass.window c) with
  | some (.loop n _ _) =>
    let j ← wordIndex 4 c.loops
    return (tag,{u with layout := record (countHeader c true) j n})
  | _ => return (tag,{u with layout := countHeader c false})

def step (wire : Bytes) (c : Step.State μ) :=
  Step.call ⟨true,true⟩ (withSourceRepeat (header wire)) c

local instance : NatCast UInt64 := ⟨UInt64.ofNat⟩

private theorem counter_eq {wire target ord} {c : Step.State μ} {s log}
    (rep : Rep wire target ord c s log) (small : c.pos.toNat < 2^32) (loop : Bool) :
    Layout.header target.toNat s.pc loop log.counts =
      (⟨(countHeader c loop).next,(countHeader c loop).result⟩ : Layout.Counters UInt64) := by
  have test : (c.pos.toUInt32 = c.layout.offset) ↔ s.pc = target.toNat := by
    rw [← UInt32.toNat_inj, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt small, rep.offset, rep.reader.pos]
  simp [Layout.header, countHeader, rep.next, rep.result, test]

private theorem update_reader {c : Step.State μ} {s : Scan.State} (p : ScanStack.Rep c s) (l : Step.Layout) :
    ScanStack.Rep {c with layout := l} s := ⟨p.pos,p.limit,p.depth,p.loops,p.slots⟩

/-- Layout-mode source and native headers consume the same physical range and
preserve the physical frame/ordinal storage and both counters. -/
theorem step_inside {wire : Bytes} {target : UInt32} {ord : Fin 4 → Option UInt8}
    {c : Step.State μ} {s t : Scan.State} {log : Layout.Log UInt64}
    (rep : Rep wire target ord c s log) (safe : Scan.Valid wire.length s)
    (size : wire.length ≤ 4000000) (inside : c.pos ≠ c.limit)
    (more : Scan.step wire s = .inr t) (ordFn : Nat → Nat) :
    ∃ out, step wire c = some (.more,out) ∧ out.payload = c.payload ∧
      Rep wire target ord out t (Layout.observe wire target.toNat ordFn s log) := by
  have ne : s.pc ≠ s.limit := by
    intro eq; exact inside (UInt64.toNat_inj.mp (rep.reader.pos.trans (eq.trans rep.reader.limit.symm)))
  have small : c.pos.toNat < 2^32 := by
    have hp := safe.window
    rw [rep.reader.pos]; omega
  have decoded := ScanHeader.decode_eq (ScanPass.cursor_le wire rep.reader safe size) (by decide)
  rw [ScanPass.window_eq, rep.reader.pos, rep.reader.limit] at decoded
  have scopes := rep.scopes.next target.toNat ordFn more
  have plain := ScanPass.step_inside rep.reader safe size inside
  unfold ScanPass.Agrees at plain
  rw [more] at plain
  obtain ⟨u, base, reader, payload⟩ := plain
  rw [ScanPass.step, Step.call_header _ _ _ inside] at base
  have src := Step.call_header ⟨true,true⟩ (withSourceRepeat (header wire)) c inside
  change step wire c = ((header wire ⟨true,true⟩ c).map _) at src
  rw [header, decoded] at src
  have same : ScanPass.header wire ⟨true,true⟩ c = ScanPass.header wire ⟨true,false⟩ c := rfl
  rw [same] at src
  change ((ScanPass.header wire ⟨true,false⟩ c).map _) = some (Status.more,u) at base
  rw [ScanPass.header, decoded] at base src
  rw [Scan.step, if_neg ne] at more
  unfold Layout.observe at scopes ⊢
  rw [if_neg ne] at scopes ⊢
  cases bytes : rangeBytes wire s.pc s.limit with
  | nil => simp [bytes] at more
  | cons h tail =>
    rw [bytes] at more base src scopes
    dsimp only at base src
    simp only [CHeader.fromAction_eq] at more scopes ⊢
    cases parsed : frame h tail with
    | none => simp [parsed] at more
    | some fr =>
      rw [parsed] at more base src scopes
      cases fr with
      | success => contradiction
      | op args rest =>
        cases more
        cases base
        simp only [bind, Option.bind_some, pure] at src
        rw [src]
        refine ⟨_, rfl, payload, update_reader reader _, rep.offset, rep.ordinals, ?_, ?_, ?_, scopes⟩
        · exact (congrArg Layout.Counters.next (counter_eq rep small false)).symm
        · exact (congrArg Layout.Counters.selected (counter_eq rep small false)).symm
        · exact rep.stack.transport _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl)
      | branch sel w yes no rest =>
        dsimp only at more
        split at more <;> try contradiction
        cases more
        have depthEq := rep.reader.depth
        have loopsEq := rep.reader.loops
        have le : c.loops ≤ c.depth := by
          simp only [UInt32.le_iff_toNat_le, loopsEq, depthEq]; exact List.countP_le_length
        have count := Scan.count_depth s.frames
        have depth : (c.depth - c.loops).toNat = Scan.ifs s.frames := by
          rw [UInt32.toNat_sub_of_le _ _ le,depthEq,loopsEq]; omega
        have enough : ¬ (c.depth - c.loops).toNat ≥ 32 := by omega
        have free : s.frames.length < 36 := by have := safe.2.2.2; omega
        let i : Fin 36 := ⟨s.frames.length, free⟩
        have idx : wordIndex 36 c.depth = some i := by simp [wordIndex,depthEq,i,free]
        simp only [enough, if_false, ScanPass.enter, idx, bind, Option.bind_some, pure] at src base
        cases base
        rw [src]
        refine ⟨_, rfl, payload, update_reader reader _, rep.offset, rep.ordinals, ?_, ?_, .branch ?_, scopes⟩
        · exact (congrArg Layout.Counters.next (counter_eq rep small false)).symm
        · exact (congrArg Layout.Counters.selected (counter_eq rep small false)).symm
        · apply rep.stack.transport
          · intro k hk
            have ne : k ≠ i := fun eq => by subst k; exact Nat.lt_irrefl _ hk
            simp [ScanStack.push,ne]
          · intros; rfl
          · intros; rfl
      | loop n body rest =>
        dsimp only at more
        split at more <;> try contradiction
        cases more
        have depthEq := rep.reader.depth
        have loopsEq := rep.reader.loops
        have count := Scan.count_depth s.frames
        have room : c.loops.toNat < 4 := by omega
        have free : s.frames.length < 36 := by have := safe.2.2.1; omega
        let i : Fin 36 := ⟨s.frames.length, free⟩
        let j : Fin 4 := ⟨c.loops.toNat,room⟩
        have idx : wordIndex 36 c.depth = some i := by simp [wordIndex,depthEq,i,free]
        have jdx : wordIndex 4 c.loops = some j := by simp [wordIndex,j,room]
        have short := ExecuteControl.loop_length parsed
        have len32 : body.length.toUInt8.toNat = body.length := UInt8.toNat_ofNat_of_lt' short
        obtain ⟨pre, width, part⟩ := frame_partitions _ _ _ parsed
        have lhs := congrArg List.length bytes
        have lens := congrArg List.length part
        simp only [List.length_append] at lens
        simp [rangeBytes] at lhs
        have fits : c.pos.toNat + 3 + body.length < 2^32 := by
          have := safe.window; rw [rep.reader.pos]; omega
        have stop : (c.pos.toNat + 3 + body.length).toUInt32.toNat = c.pos.toNat + 3 + body.length :=
          UInt32.toNat_ofNat_of_lt' fits
        simp only [Nat.not_le.mpr room, if_false, ScanPass.enter, idx, jdx, bind, Option.bind_some, pure] at src base
        cases base
        rw [src]
        refine ⟨_, rfl, payload, update_reader reader _, rep.offset, rep.ordinals, ?_, ?_, ?_, scopes⟩
        · exact (congrArg Layout.Counters.next (counter_eq rep small true)).symm
        · exact (congrArg Layout.Counters.selected (counter_eq rep small true)).symm
        · let word : ScanStack.Frame := ⟨c.limit.toUInt32, (c.pos.toNat + 3 + body.length).toUInt32,
            c.ordinal, body.length.toUInt8, 1⟩
          refine Stack.loop _ i j rfl loopsEq word ?_ len32 ?_ n ?_ rfl ?_ ?_
          · simp [ScanStack.push,word]
          · simp [record, countHeader, rep.next]
          · simp [record]
          · simp only [word, UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32, len32, stop]; omega
          · apply rep.stack.transport
            · intro k hk
              have ne : k ≠ i := fun eq => by subst k; exact Nat.lt_irrefl _ hk
              simp [ScanStack.push,ne]
            · intro k hk
              have ne : k ≠ j := fun eq => by subst k; change c.loops.toNat < _ at hk; omega
              simp [record,countHeader,ne]
            · intro k hk
              have ne : k ≠ j := fun eq => by subst k; change c.loops.toNat < _ at hk; omega
              simp [record,countHeader,ne]

end RegScript.CSource.LayoutPass
