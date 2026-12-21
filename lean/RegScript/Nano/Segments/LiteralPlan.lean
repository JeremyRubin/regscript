import RegScript.Nano.Segments.LiteralSource

set_option maxRecDepth 4096

namespace RegScript.NanoBase.WalkPayload
open CandidateProbe ControlBranch OperandFrame

theorem inlineAt (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (pc : Nat)
    (f : Frame m) (args : Bytes) (wire : UlebSelect.Encoded (fun j bit => p.source.pin (p.code (pc+2+j) bit)) f args) :
    eval (inline p stack dst pc (2+args.length)) f=(VM.readCompact args).bind fun q =>
      if q.1≤520 ∧ q.1=q.2.length then (run (p.fee (VM.units q.1)) f).bind fun g =>
        eval (putRow p stack dst (LiteralRow.pins p.code (pc+2+(args.length-q.2.length)) q.1)) g else none := by
  cases args with
  | nil => rfl
  | cons b args =>
    let input := b::args
    have length : 2+input.length-2=input.length := by omega
    rw [inline,if_neg (by simp;omega),length]
    erw [compactBytes _ input _ _ _ f wire]
    cases parsed : VM.readCompact input with
    | none => rfl
    | some q =>
      obtain ⟨count,tail⟩ := q
      have facts := (compactBounds input tail count parsed).2.1
      have same : input.length=(b::args).length := rfl
      simp only [Option.bind_some]
      by_cases valid : count≤520 ∧ count=tail.length
      · rw [if_pos valid,if_neg (by omega),if_pos (by omega)]
        rfl
      · rw [if_neg valid];split
        · rfl
        · rw [if_neg (by omega)];rfl

theorem argumentAt (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (f : Frame m)
    (pos : Nat) (offset : number f p.cursor.pin=pos) (inside : pos≤p.length) (input : Bytes)
    (size : input.length=p.length-pos)
    (wire : UlebSelect.Encoded (fun j bit => p.source.pin (p.stream (pos+j) bit)) f input) :
    eval (argument p stack dst 2) f=(VM.readCompact input).bind fun q =>
      let used := input.length-q.2.length
      if q.1≤520 ∧ q.1≤q.2.length then (run (p.fee (VM.units q.1)) f).bind fun g =>
        eval (putRow p stack dst (LiteralRow.pins p.stream (pos+used) q.1))
          (p.cursor.put g (fun j => (pos+used+q.1).testBit j.val)) else none := by
  have jump (next : Nat → Plan m) : eval (.word p.cursor.pin p.length next) f=eval (next pos) f := by
    change (if number f p.cursor.pin≤p.length then eval (next (number f p.cursor.pin)) f else none)=_
    rw [offset,if_pos inside]
  rw [argument,if_pos rfl]
  erw [jump]
  rw [←size]
  erw [compactBytes _ input _ _ _ f wire]
  cases parsed : VM.readCompact input with
  | none => rfl
  | some q =>
    obtain ⟨n,tail⟩ := q
    have facts := compactBounds input tail n parsed
    simp only [Option.bind_some]
    by_cases valid : n≤520 ∧ n≤tail.length
    · rw [if_pos valid,if_neg (by omega)]
      change eval (if pos+(input.length-tail.length)+n≤p.length then
        (p.fee.plan (VM.units n)).seq ((Plan.action (p.cursor.link (Product.constant (fun j =>
          (pos+(input.length-tail.length)+n).testBit j.val)))).seq _) else WalkValue.fail) f=_
      rw [if_pos (by omega),eval,Fee.eval_plan]
      apply congrArg (Option.bind (run (p.fee (VM.units n)) f))
      funext g;simp only [eval,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some]
    · rw [if_neg valid];split
      · rfl
      · change eval (if pos+(input.length-tail.length)+n≤p.length then _ else WalkValue.fail) f=none
        rw [if_neg (by omega)];rfl

end RegScript.NanoBase.WalkPayload
