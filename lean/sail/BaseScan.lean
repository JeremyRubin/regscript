import BaseFixed
import BaseVector

/-! Complete linked scan_base call, including truncated operands and
  unassigned families. The ordinary header corollary excludes markers. -/
namespace RegScript.RV64.SailProof.Base

open Verifier CSource.BaseScan

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Scanner (text bytes : List Nat) (addr : Nat) (l : Site) : Prop where
  select : Select (loadLinked text 0) l
  fixed : Fixed (loadLinked text 0) l
  tail : Skip (loadLinked text 0) l
  join : VectorCode (loadLinked text 0) l 8 0 14
  chain : VectorCode (loadLinked text 0) l 21 4 15
  byte : Link.Leaf text l.byte rsByteBytes
  take : Link.Leaf text l.take rsTakeBytes
  pop : Link.Epilogue (loadLinked text 0) (l.start+49) 32 slots
  table : ∀ {domain : Nat → Prop} {m : RAM}, Link.Rodata domain addr bytes m → Widths domain m

theorem routes (i : Nat) :
    (target i = 8 ∧ selected i = .vector 0) ∨
    (target i = 21 ∧ selected i = .vector 4) ∨
    (target i = 34 ∧ selected i = .fixed (width i)) := by
  by_cases join : i = 6
  · subst i; exact .inl ⟨rfl,rfl⟩
  by_cases chain : i = 14
  · subst i; exact .inr (.inl ⟨rfl,rfl⟩)
  right; right
  constructor
  · simp [target, join, chain]
  have arms : program.cases = [(6,0), (14,4)] := rfl
  simp [selected, Switch.select, arms, width, Ne.symm join, Ne.symm chain]

variable {domain : Nat → Prop} {v w : Registers} {pc p len fuel addr : Nat}
  {s : Cpu} {m a : RAM} {text bytes : List Nat} {l : Site} {bs : List UInt8}

theorem Scanner.operands (code : Scanner text bytes addr l)
    (hit : Link.AtPC text domain s fuel (l.start+target (v 11)) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (op : w 11 = v 11)
    (bound : v 11 < 16) (table : Widths domain a) :
    Done text domain s l v m p len (suffix (selected (v 11)) bs) := by
  rcases routes (v 11) with ⟨site,fmt⟩ | ⟨site,fmt⟩ | ⟨site,fmt⟩ <;>
    rw [site] at hit <;> rw [fmt]
  · exact code.join.run code.tail code.byte code.take hit h r input (by decide) (by decide)
  · exact code.chain.run code.tail code.byte code.take hit h r input (by decide) (by decide)
  · exact code.fixed.run code.tail code.take hit h r input op bound table

theorem Scanner.run (code : Scanner text bytes addr l)
    (hit : Link.AtPC text domain s fuel l.start v m) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len m bs) (bound : v 11 < 16)
    (rom : Link.Rodata domain addr bytes m) (safe : 0x193ac ≤ base v ∨ v 2 ≤ 0x1939c) :
    ∃ cost u a, Preserved v u ∧ Kept v a m ∧
      Result v p len a (u 10) (suffix (selected (v 11)) bs) ∧
      Link.AtPC text domain s cost pc u a := by
  obtain ⟨_, _, live, op, branch⟩ := code.select.run code.byte.toImage hit r
  obtain ⟨_, _, a, active, out, next⟩ := code.operands branch live r (r.input input) op bound
    ((code.table rom).saved r safe)
  obtain ⟨u, abi, status, path⟩ := active.finish code.byte.toImage code.pop r next
  exact ⟨_, u, a, abi, active.kept, status.symm ▸ out, path⟩

theorem Scanner.frame (code : Scanner text bytes addr l)
    (hit : Link.AtPC text domain s fuel l.start v m) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len m bs)
    (rom : Link.Rodata domain addr bytes m) (safe : 0x193ac ≤ base v ∨ v 2 ≤ 0x1939c)
    (header : UInt8) (arg : v 11 = header.toNat / 16)
    (family : header.toNat / 16 ∈ [0,4,6,7,13,14]) :
    ∃ cost u a, Preserved v u ∧ Kept v a m ∧ Link.AtPC text domain s cost pc u a ∧
      match Wire.frame header bs with
      | none => u 10 = 0
      | some (.op _ rest) => u 10 = 1 ∧ OperandReader (v 10) p len a rest
      | _ => False := by
  have := header.toNat_lt
  obtain ⟨cost, u, a, abi, kept, out, path⟩ := code.run hit r input (by omega) rom safe
  refine ⟨cost, u, a, abi, kept, path, ?_⟩
  rw [arg] at out
  rw [← suffix_eq header bs family]
  cases eq : suffix (selected (header.toNat / 16)) bs <;> rw [eq] at out <;> exact out

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Base
