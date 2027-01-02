import RegScript.CSource.Physical.ActiveReader
import RegScript.CSource.Batch.Walk

namespace RegScript.CSource.Physical.ActiveWalk
open ReleaseControl (Directory Frame Effects Invoke)
open ReleaseExecHeader

/-- The extension dispatch changes only operands of ordinary operations
and early markers. Control frames retain their original source grammar. -/
theorem frameShape {d : Directory} {defn : Option Nat} {loops : Nat}
    {h : UInt8} {tail : Bytes} {f : Frame}
    (hit : Extensions.reader d defn loops h tail = some f) :
    ReleaseControl.frame d defn loops h tail = some f ∨
    f = .ordinary .success ∨ ∃ args rest, f = .ordinary (.op args rest) := by
  unfold Extensions.reader at hit
  split at hit
  · right
    rename_i op _
    obtain ⟨fr,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    have fixed (n : Nat) (ok : Wire.fixed n tail = some fr) :
        ∃ args rest, Frame.ordinary fr = .ordinary (.op args rest) := by
      rw [Wire.CPolicyFrame.fixed_prefix] at ok
      split at ok <;> cases ok
      exact ⟨_,_,rfl⟩
    cases op <;> simp only [Extensions.Opcode.frame] at read
    · obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
      exact .inr (fixed _ read)
    · exact .inr (fixed _ read)
    · obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
      split at read <;> first | exact .inr (fixed _ read) | (cases read; left; rfl)
    · obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
      exact .inr (fixed _ read)
    · obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
      exact .inr (fixed _ read)
    · obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
      exact .inr (fixed _ read)
    · split at read <;> first | exact .inr (fixed _ read) | contradiction
    · exact .inr (fixed _ read)
  · rcases Extensions.Packing.scan_cases hit with hit | rfl | ⟨args,rest,_,rfl⟩
    · exact .inl hit
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_,_,rfl⟩)

instance : ReleaseControl.FrameGrammar Extensions.reader where
  parts := Extensions.reader_parts
  inherited := fun _ _ _ _ _ _ => rfl
  loop := by
    intro d defn loops h count tail body rest read
    rcases frameShape read with old | bad | ⟨_,_,bad⟩
    · exact ReleaseControl.loop_bytes _ _ _ _ _ _ _ _ old
    · cases bad
    · cases bad

variable {ctx : Invocation}

private theorem action_eq (e : Effects (Machine ctx))
    (ops : BatchCursor.CellServices e.move e.peek e.debit e.write)
    (call : Invoke (Machine ctx)) (d : Directory) (ords : List Nat) (ifs pc : Nat) (h : UInt8)
    (tail : Bytes) (s : Machine ctx) (f : Frame) {defn : Option Nat} {loops : Nat}
    (fits : d.cursorBanks.length ≤ ctx.backing.slots)
    (named : BatchCursor.Named (ReleaseControl.arities d))
    (hit : Extensions.reader d defn loops h tail = some f) :
    BatchCursor.execute e call d ords ifs pc h tail s f =
      some (ReleaseReplay.enter e call ords ifs pc h s f) := by
  rcases frameShape hit with old | rfl | ⟨args,rest,rfl⟩
  · rw [BatchCursor.execute_eq e ops _ _ _ _ _ _ _ _ _ fits named old,
      ReleaseExecHeader.execute_eq _ _ _ _ _ _ _ _ _ _ _ _ old]
  · simp only [BatchCursor.execute,execute,ReleaseReplay.enter,HeaderProgram.selected_eq,
      HeaderProgram.program,HeaderDispatch.paid_eq,bind,Option.bind_map,Function.comp_def]
  · have part : tail = args ++ rest := Extensions.reader_parts _ _ _ _ _ _ hit
    have prefix_ : tail.take (tail.length - rest.length) = args := by rw [part]; simp
    simp only [BatchCursor.execute,execute,ReleaseReplay.enter,HeaderProgram.selected_eq,
      HeaderProgram.program,HeaderDispatch.paid_eq,bind,Option.bind_map,Function.comp_def,prefix_]

/-- Both a main header and a routine header receive the current physical
stack. Batch records replay their wire bytes with the reserved cursor slots. -/
def header (e : Effects (Machine ctx)) (call : Invoke (Machine ctx)) (d : Directory)
    (defn : Option Nat) (outer : List Nat) (wire : Bytes) : ExecRange.Transition (Machine ctx) :=
  fun s => do
    let ords ← activeOrds outer s
    let r := ScanEngine.window s
    let (h,after) ← Reader.byte? wire r
    let tail := after.unread wire
    let f ← activeReader d defn s.loops.toNat h tail
    let action ← BatchCursor.execute e call d ords (s.depth-s.loops).toNat r.pos h tail s.payload f
    match action.bind (materialize s tail f) with
    | none => return (.invalid,s)
    | some t => return (.complete,t)

theorem onFrame (e : Effects (Machine ctx))
    (ops : BatchCursor.CellServices e.move e.peek e.debit e.write)
    (call : Invoke (Machine ctx)) (d : Directory) (defn : Option Nat)
    (outer : List Nat) (wire : Bytes) (fits : d.cursorBanks.length ≤ ctx.backing.slots)
    (named : BatchCursor.Named (ReleaseControl.arities d)) :
    ExecRange.OnFrame Extensions.reader e call d defn outer wire (header e call d defn outer wire) := by
  intro a h tail f live bytes hit ords active inside
  have len := Reader.unread_length live
  rw [bytes,List.length_cons] at len
  have narrow : tail.length < 2^32 := by have := live.fits; omega
  have after : ((ScanEngine.window a).skip 1).unread wire = tail := by
    rw [Reader.unread_skip,bytes]; rfl
  rw [stepWith,Step.call_header _ _ _ inside]
  simp only [Step.withSourceRepeat,header,active,PolicyRead.byte_step live,bytes,
    List.head?_cons,Option.map_some,bind,Option.bind_some,after,
    activeReader_eq _ _ _ _ _ narrow,hit,action_eq e ops call d _ _ _ _ _ _ _ fits named hit,pure]
  rw [show (ScanEngine.window a).pos = a.pos.toNat from rfl]
  cases (ReleaseReplay.enter e call ords (a.depth-a.loops).toNat a.pos.toNat h
    a.payload f).bind (materialize a tail f) <;> rfl

end RegScript.CSource.Physical.ActiveWalk
