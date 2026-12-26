import Zstd.Huffman.StreamsJumpCode
import Zstd.Huffman.StreamsBits

/-! The final cursor consumes the rest of the payload. If the
    first three segments supply all literals, its marker must be
    the only bit in that stream. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

variable {left : Nat}

theorem EndCode.thirdCursor (code : EndCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input)
    (keep : Keep v t) (same : Stable v m a)
    (hit : Link.AtPC text domain s fuel (start+886) t a)
    (sum : rv.plus (t 5) (t 17) = left) (small : left < 2^31) :
    if t 15 = t 12 then Reject text domain s start v m
    else Link.AtPC text domain s (fuel+3) (start+889) (put t 17 left)
      (storeLE a 4 (v 2+152) left) := by
  have path : Link.AtPC text domain s (fuel+3)
      (if t 15 = t 12 then start+502 else start+889) (put t 17 left)
      (storeLE a 4 (v 2+152) left) := by
    apply hit.then_segment image (by decide)
    rw [code.third,keep.stack,h.addr 152 (by decide),sum]
    refine Link.Reaches.store (show rv.low (put t 17 left 17) = left from
      Nat.mod_eq_of_lt (by omega : left < 2^32)) ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  split at path
  · rename_i empty
    rw [if_pos empty]
    refine ⟨_,_,_,?_,same.store (by omega) (by omega),.inl path⟩
    intro i free
    rw [put,if_neg (by simp at free; omega),keep i free]
  rename_i ok
  rw [if_neg ok]
  exact path

private theorem addWord {x y : Nat} (sum : rv.plus x y = left) (small : left < 2^31) :
    rv.addWord x y = left := by
  change add x y = left at sum
  change addw x y = left
  unfold add at sum
  rw [addw,sx,if_pos (by omega)]
  omega

private theorem triple {n : Nat} (small : n ≤ 131072) :
    rv.addWord (rv.left n 1) n = 3*n := by
  change addw (slli _ _) _ = _
  rw [slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),addw,Nat.mod_eq_of_lt (by omega),
    sx,if_pos (by omega)]
  omega

theorem EndCode.finish (code : EndCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input)
    (keep : Keep v t) (same : Stable v m a)
    (hit : Link.AtPC text domain s fuel (start+1472) t a)
    (sum : rv.plus (t 15) (t 12) = left) (small : left < 2^31)
    (seg : t 11 = (v 8+3)/4) :
    Result text domain s start v m (if 3*((v 8+3)/4) < v 8 ∨ left = 0 then
      some (storeLE a 4 (v 2+168) left) else none) := by
  let q := put (put t 12 left) 15 (rv.left (t 11) 1)
  let r := put q 11 (3*t 11)
  have bound : t 11 ≤ 131072 := by have := h.count; omega
  have value : r 12 = left := rfl
  have hold : Keep v r := by
    intro i free
    rw [←keep i free]
    simp at free
    simp only [r,q,put,free,↓reduceIte]
  have stable : Stable v m (storeLE a 4 (v 2+168) left) := same.store (by omega) (by omega)
  have path : Link.AtPC text domain s (fuel+5)
      (if 3*t 11 ≥ v 8 then start+1478 else start+1477) r (storeLE a 4 (v 2+168) left) := by
    apply hit.then_segment image (by decide)
    rw [code.last]
    dsimp only
    rw [keep.stack,keep 8 (by decide),h.addr 168 (by decide),addWord sum small]
    rw [show put (put t 12 left) 15 (rv.left (t 11) 1) = q from rfl,
      show q 15 = rv.left (t 11) 1 from rfl,triple bound]
    refine Link.Reaches.store (show rv.low (r 12) = left from
      Nat.mod_eq_of_lt (by omega : left < 2^32)) ?_
    rw [show put q 11 (3*t 11) 11 = 3*t 11 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  split at path
  · have test := code.check rv r
    rw [value] at test
    by_cases empty : left = 0
    · rw [if_neg (fun ne => ne empty)] at test
      rw [if_pos (.inr empty)]
      have next := path.then_tail image (by decide) test
      exact ⟨stable,_,_,hold,next.then_tail image (by decide) (code.empty rv _)⟩
    rw [if_pos empty] at test
    rw [if_neg (by omega)]
    exact ⟨_,_,_,hold,stable,.inl (path.then_tail image (by decide) test)⟩
  rw [if_pos (by omega)]
  exact ⟨stable,_,_,hold,path.then_tail image (by decide) (code.nonempty rv _)⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
