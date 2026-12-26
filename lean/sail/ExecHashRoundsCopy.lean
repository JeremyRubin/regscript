import ExecHashRoundsCode
import ExecHashRoundsFrame
import Link.ServiceCall

/-! A digest produces 32 bytes. Only the requested prefix is copied
  from the helper stack. The last span then points at this copy, even
  when the counter has just reached the end of the interval. -/
namespace RegScript.RV64.SailProof.HashOp.Rounds

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc helper fuel i : Nat} {xs : Bytes}

def copyRAM (v : Registers) (m : RAM) :=
  let a := Link.moveBytes m (v 28) (base v) (v 14)
  storeLE (storeLE a 8 (last v+16) (v 28)) 8 (last v+24) (v 14)

theorem copyRAM.keep {j : Nat} (output : j < v 28 ∨ v 28+v 14 ≤ j)
    (span : j < last v+16 ∨ last v+32 ≤ j) : copyRAM v m j = m j := by
  unfold copyRAM
  iterate 2 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  exact if_neg (by omega)

theorem copyRAM.words (stack : Stack domain v pc) (m : RAM) :
    readLE (copyRAM v m) 8 (last v+16) = v 28 ∧ readLE (copyRAM v m) 8 (last v+24) = v 14 := by
  unfold copyRAM
  exact ⟨(Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ (stack.fits 28)),
    read_store _ _ _ _ (stack.fits 14)⟩

theorem copyRAM.borrow (hi : v 28+v 14 ≤ v 11) (room : last v+32 ≤ 2^64)
    (dest : Mapped domain (v 14) (v 28)) (size : v 14 ≤ 32)
    (src : SourceOp.Borrow domain m (base v) xs) (len : xs.length = 32) :
    SourceOp.Borrow domain (copyRAM v m) (v 28) (xs.take (v 14)) := by
  have := show v 11 ≤ last v by unfold last; omega
  have count : (xs.take (v 14)).length = v 14 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  refine ⟨by rw [count]; omega, by rw [count]; exact dest, ?_⟩
  intro j b found
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  rw [count] at inside
  rw [List.getElem?_take, if_pos inside] at found
  rw [readLE, copyRAM, store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega), Link.moveBytes.read _ inside]
  exact src.bytes _ _ found

private theorem LoopCode.resumeCopy (code : LoopCode (loadLinked text 0) helper)
    (image : Link.Image text) (ready : Ready s t (ptr (helper+46)))
    (cover : Covers s (Link.moveBytes m (v 28) (base v) (v 14)) domain)
    (active : Active domain v t pc (copyRAM v m) i)
    (room : last v+32 ≤ 2^64) (order : i < v 16) (bound : v 16 ≤ 255) :
    Link.AtPC text domain s 4 (if v 16 ≠ i+1 then helper+31 else helper+50)
      (put t 18 (i+1)) (copyRAM v m) := by
  have increment : rv.addWord i 1 = i+1 := by
    simp only [rv, addw, sx]
    split <;> omega
  apply image.segment (by decide) ready cover
  rw [code.step,active.index,increment,active.tail,active.output,active.size,active.stop,
    show rv.plus (last v) 16 = last v+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (last v) 24 = last v+24 from Nat.mod_eq_of_lt (by omega)]
  iterate 2 refine Link.Reaches.store rfl ?_
  change Link.Reaches _ (if v 16 ≠ i+1 then _ else _) _ _
  split <;> exact Link.Reaches.tail _ _ _ _

theorem LoopCode.copyStep (code : LoopCode (loadLinked text 0) helper) (svc : Link.Services)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+41) w m)
    (active : Active domain v w pc m i)
    (lo : v 2 ≤ v 28) (hi : v 28+v 14 ≤ v 11) (room : last v+32 ≤ 2^64)
    (dest : Mapped domain (v 14) (v 28)) (size : v 14 ≤ 32)
    (order : i < v 16) (bound : v 16 ≤ 255)
    (src : SourceOp.Borrow domain m (base v) xs) (len : xs.length = 32) :
    Link.ThroughServices text domain svc (fun back =>
      ∃ t, Active domain v t pc (copyRAM v m) (i+1) ∧
        SourceOp.Borrow domain (copyRAM v m) (v 28) (xs.take (v 14)) ∧
        Link.AtPC text domain back 4 (if v 16 ≠ i+1 then helper+31 else helper+50)
          t (copyRAM v m)) s := by
  have := active.stack.top
  have := active.stack.fits 2
  have high : v 11 ≤ last v := by unfold last; omega
  let u := put (copyArgs rv w) 1 (address (helper+46))
  have setup := hit.then_tail image (by decide) (code.setup rv w)
  have call : Link.AtPC text domain s (fuel+3+2) 49152 u m :=
    setup.then_tail image (by decide) (Replay.direct_call code.copy _)
  have live : Active domain v u pc m i := by
    unfold u copyArgs
    iterate 4 refine Active.put ?_ _ _ (by decide)
    exact active
  have target : u 10 = v 28 :=
    (congrArg (rv.plus · 0) active.output).trans (Nat.mod_eq_of_lt (active.stack.fits 28))
  have source : u 11 = base v :=
    (congrArg (rv.plus · 0) active.sp).trans (Nat.mod_eq_of_lt (by omega))
  have count : u 12 = v 14 :=
    (congrArg (rv.plus · 0) active.size).trans (Nat.mod_eq_of_lt (active.stack.fits 14))
  have abi : Link.CopyCall domain u (helper+46) := by
    refine ⟨⟨rfl, by omega, by rw [target,count]; exact dest, by omega,
      fun k l h => src.mapped k (by omega) (by omega)⟩, by omega⟩
  apply Link.ThroughMemory.services
  refine .copy call abi ?_
  intro back t ready cover held
  rw [target,source,count] at cover
  have next : Active domain v t pc (copyRAM v m) i :=
    live.resume held (fun j l h => copyRAM.keep (by omega) (by omega))
  exact .done ⟨_, next.advance (i+1), copyRAM.borrow hi room dest size src len,
    code.resumeCopy image ready cover next room order bound⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp.Rounds
