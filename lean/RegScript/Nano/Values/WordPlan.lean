import RegScript.Nano.Values.WordFields

namespace RegScript.NanoBase.WalkPayload
open VM CandidateProbe ControlBranch OperandFrame

theorem fromField (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (pos : Nat) (field : NumberField)
    (f : Frame m) (fit : pos+field.tagBytes+field.width≤p.length) :
    eval (word p stack dst pos field.tagBytes field.width field.fee) f=(run (p.fee field.fee) f).bind fun g =>
      eval (putRow p stack dst (littleWord p.stream (pos+field.tagBytes) field.width))
        (p.cursor.put g (fun j => (pos+field.tagBytes+field.width).testBit j.val)) := by
  rw [word,if_pos fit,eval,Fee.eval_plan]
  apply congrArg (Option.bind (run (p.fee field.fee) f))
  funext g
  change ((run (p.cursor.link (Product.constant _)) g).bind _)=_
  simp only [Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some]

theorem readField (p : Ports n m bs cs) (stack : 0<bs) (dst : Fin 16) (f : Frame m) (compact : Bool)
    (pos : Nat) (offset : number f p.cursor.pin=pos) (inside : pos≤p.length)
    (xs : Bytes) (length : xs.length=p.length-pos)
    (wire : UlebSelect.Encoded (fun j bit => p.source.pin (p.stream (pos+j) bit)) f xs) :
    eval (readWord p stack dst compact 2) f=(numberField compact xs).bind fun field =>
      (run (p.fee field.fee) f).bind fun g =>
        eval (putRow p stack dst (littleWord p.stream (pos+field.tagBytes) field.width))
          (p.cursor.put g (fun j => (pos+field.tagBytes+field.width).testBit j.val)) := by
  have jump (next : Nat → Plan m) : eval (.word p.cursor.pin p.length next) f=eval (next pos) f := by
    change (if number f p.cursor.pin≤p.length then eval (next (number f p.cursor.pin)) f else none)=_
    rw [offset,if_pos inside]
  rw [readWord,if_pos rfl]
  erw [jump]
  cases compact with
  | false =>
    simp only [Bool.false_eq_true,if_false,numberField,guard,bind,pure]
    by_cases fit : 4≤xs.length
    · rw [if_pos fit,Option.bind_some,Option.bind_some]
      exact fromField p stack dst pos ⟨0,4,littleEndian (xs.take 4),1⟩ f (by change pos+0+4≤p.length;omega)
    · rw [if_neg fit,word,if_neg (by omega)];rfl
  | true =>
    simp only [if_true,numberField,bind,pure]
    rw [←length];erw [compactBytes _ xs _ _ _ f wire]
    cases parsed : readCompact xs with
    | none => rfl
    | some q =>
      obtain ⟨n,r⟩ := q
      obtain ⟨short,_,_,_,room,live⟩ := compactLayout xs r n parsed
      simp only [Option.bind_some]
      by_cases small : n≤252
      · rw [if_neg (by omega),if_pos small,Option.bind_some]
        have used := (short small).1
        exact fromField p stack dst pos ⟨0,1,n,1⟩ f (by change pos+0+1≤p.length;omega)
      · rw [if_pos (by omega),if_neg small,Option.bind_some]
        exact fromField p stack dst pos ⟨1,xs.length-r.length-1,n,if xs.length-r.length=9 then 2 else 1⟩ f
          (by change pos+1+(xs.length-r.length-1)≤p.length;omega)

end RegScript.NanoBase.WalkPayload
