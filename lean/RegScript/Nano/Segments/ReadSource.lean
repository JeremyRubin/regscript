import RegScript.Nano.Mounted.Row

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

namespace RegScript.NanoBase.WalkPayload
open CandidateProbe ControlBranch OperandFrame ReleaseMachine

/-- A fixed-width witness read uses an operand byte and the live cursor.
The last byte may be consumed exactly; a short or zero-width read fails. -/
theorem readAt (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (pc : Nat) (f : Frame m) (width : UInt8)
    (operand : octet f (fun j => p.source.pin (p.code (pc+1) j))=width)
    (pos : Nat) (offset : number f p.cursor.pin=pos) (inside : pos≤p.length) :
    eval (read p stack dst pc 2) f=if width.toNat>0 ∧ pos+width.toNat≤p.length then
      eval (putRow p stack dst (LiteralRow.pins p.stream pos width.toNat))
        (p.cursor.put f (fun j => (pos+width.toNat).testBit j.val)) else none := by
  have byte (pins : Fin 8 → Fin m) (cap : Nat) (next : Nat → Plan m) (v : UInt8) (h : octet f pins=v) :
      eval (.word pins cap next) f=(if v.toNat≤cap then eval (next v.toNat) f else none) := by
    change (if (octet f pins).toNat≤cap then eval (next (octet f pins).toNat) f else none)=_
    rw [h]
  rw [read,if_pos rfl]
  erw [byte _ _ _ width operand]
  by_cases valid : width.toNat≤min 255 p.length
  · rw [if_pos valid]
    by_cases zero : width.toNat=0
    · rw [if_pos zero,if_neg (by omega)];rfl
    · rw [if_neg zero]
      have jump (pins : Fin 64 → Fin m) (next : Nat → Plan m) (h : number f pins=pos) :
          eval (.word pins p.length next) f=eval (next pos) f := by
        change (if number f pins≤p.length then eval (next (number f pins)) f else none)=_
        rw [h,if_pos inside]
      erw [jump p.cursor.pin _ offset]
      change eval (if pos+0+width.toNat≤p.length then
        (.action (p.cursor.link (Product.constant fun j => (pos+0+width.toNat).testBit j.val)) : Plan m).seq (putRow p stack dst (LiteralRow.pins p.stream (pos+0) width.toNat))
        else WalkValue.fail) f=_
      simp only [Nat.add_zero]
      by_cases room : pos+width.toNat≤p.length
      · rw [if_pos room,if_pos ⟨by omega,room⟩];simp only [eval,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some]
      · rw [if_neg room,if_neg (by omega)];rfl
  · have small := width.toNat_lt
    rw [if_neg valid,if_neg (by omega)]

theorem readSource (host : Host) (os : List Nat) (offset : Nat) (head width : UInt8) (st : State)
    (fam : head.toNat/16=0) :
    ordinary host os offset head [width] st=if width.toNat>0 ∧ width.toNat≤st.stream.length then
      (ReleaseMachine.write (head.toNat%16) (st.stream.take width.toNat) {st with code:=[],stream:=st.stream.drop width.toNat}).map Prod.snd
    else none := by
  have family_ : family head=0 := Fin.ext fam
  have target : execute host os offset head=baseTarget false host os.head? offset (head.toNat%16) .read := by
    unfold execute;rw [family_];rfl
  unfold ordinary
  rw [target]
  simp only [framed,baseTarget,CSource.ReleaseEffects.choose_eq,effects,bind,StateT.run,StateT.bind,codeByte,pure,Option.bind_some]

  by_cases live : width.toNat>0
  · simp only [guard,live,if_true,pure,StateT.pure,Option.bind_some,takeStream,Wire.span,List.length_take,bind]
    by_cases enough : width.toNat≤st.stream.length
    · rw [Nat.min_eq_left enough,if_pos rfl,if_pos ⟨True.intro,enough⟩]
      simp only [Option.bind_some]
      cases wrote : ReleaseMachine.write (head.toNat%16) (st.stream.take width.toNat) {st with code:=[],stream:=st.stream.drop width.toNat} with
      | none => rfl
      | some pair =>
        obtain ⟨⟨⟩,t⟩ := pair
        have fields := MountedTrace.writeFields _ _ _ _ wrote
        have empty : t.code=[] := congrArg State.code fields
        simp only [Option.bind_some,Option.map_some,empty,List.isEmpty_nil,if_true]
    · rw [if_neg (by omega : ¬min width.toNat st.stream.length=width.toNat),if_neg (by omega)];rfl
  · simp only [guard,live,if_false,failure,StateT.failure,Option.bind_none,false_and]

end RegScript.NanoBase.WalkPayload
