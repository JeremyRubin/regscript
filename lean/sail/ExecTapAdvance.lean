import ExecTapSibling

/-! Write the returned digest descriptor, wrap the bank cursor, and prime the registers used after the first iteration. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}
  {row storage offset : Nat}
  {d : Ring}

def commit (m : RAM) (sp : Nat) :=
  storeLE (storeLE m 8 (sp+152) (sp+33)) 8 (sp+160) 32

theorem commit.keep : Scratch sp (commit m sp) m := by
  intro j away
  unfold commit
  iterate 2 rw [store_outside _ _ _ _ _ (by omega)]

theorem commit.node (space : Space domain sp) (src : Span domain sp m (sp+33) xs) :
    Node domain sp (commit m sp) (sp+33) xs := by
  have := space.fits
  have := src.size
  refine ⟨⟨src.size,src.source.keep ?_,src.separate⟩,?_,?_⟩
  · intro j lo hi
    unfold commit
    iterate 2 rw [store_outside _ _ _ _ _ (by omega)]
  · unfold commit
    rw [Verifier.read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  exact read_store _ _ _ _ (by decide)

def afterPC (start n : Nat) := if n = 0 then start+177 else start+131

structure Stored (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (d : Ring) (depth idx n : Nat) (xs : Bytes) : Prop
    extends Active domain v w pc m d depth where
  index : w 23 = idx
  node : Node domain (base v) m (base v+33) xs
  again : n ≠ 0 → w 18 = 0x1c336 ∧ w 24 = base v+16 ∧ w 25 = n ∧
    w 26 = base v+33 ∧ w 27 = 32

theorem Stored.next (h : Stored domain v w pc m d depth idx n xs) (more : n ≠ 0) :
    Visit domain v w pc m d depth idx n (base v+33) xs false := by
  obtain ⟨seed,table,left,dest,width⟩ := h.again more
  exact ⟨h.toActive,h.index,left,h.node,fun _ => ⟨rfl,seed,table,dest,width⟩⟩

theorem parentIndex {op : Alu} (w : Registers) (n : Nat) :
    (firstAdvanceRegs op w n) 23 = (advanceRegs op w n) 23 := rfl

theorem nextIndex (current : w 23 = idx) (inside : idx < cap) (small : cap ≤ 520000) :
    advanceRegs rv w cap 23 = successor idx cap := by
  have fields (op : Alu) (r : Registers) (n : Nat) :
      let next := op.addWord (r 23) 1
      let different := op.ltU (op.xor next (op.signed 32 n)) 1
      advanceRegs op r n 23 = op.mask (op.plus different (2^64-1)) next := rfl
  have eq := fields rv w cap
  dsimp only at eq
  rw [current] at eq
  exact eq.trans (Tap.advance inside small)

theorem Code.firstNext (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+117) t a)
    (live : Comparing domain v w pc m d depth idx (n+1) p start xs ys true)
    (row : Table domain (base v) m (v 10) d)
    (inside : idx < d.cap) (short : n < 128)
    (out : Parent domain (base v) m a w t true xs ys) :
    ∃ f u, Link.AtPC text domain s f (afterPC start n) u (commit a (base v)) ∧
      Stored domain v u pc (commit a (base v)) d depth (successor idx d.cap) n
        (TapPath.parent xs ys) := by
  have active := live.toActive.keep out.kept out.scratch
  have depthEq : depth = n+1 := live.left
  have table := (out.kept 24 rfl (by decide) (by decide) (by decide) (by decide)).trans live.call.table
  have index := (out.kept 23 rfl (by decide) (by decide) (by decide) (by decide)).trans live.index
  have space := active.stack.space
  have rowEq := row.keep out.scratch
  have := row.rowFits
  let r := firstSizeRegs rv t
  have good : Link.AtPC text domain s (fuel+2) (start+119) r a := by
    apply hit.then_segment image (by decide)
    rw [code.firstSize,out.size]
    exact Link.Reaches.tail _ _ _ _
  let u := firstAdvanceRegs rv r d.cap
  have prep : Link.AtPC text domain s (fuel+2+9) (if n = 0 then start+177 else start+128)
      u (commit a (base v)) := by
    apply good.then_segment image (by decide)
    have cap : rv.plus d.row 4 = d.row+4 := Nat.mod_eq_of_lt (by omega)
    have ptr : r 2 = base v := active.sp
    have right : r 22 = d.row := active.row
    have src : r 25 = base v+33 := out.dest
    rw [code.firstAdvance,right,cap,ptr,src]
    simp (disch := decide) only [space.addr]
    refine Link.Reaches.load (fun j lo hi => row.rowSpan j (by omega) (by omega)) rowEq.capacity ?_
    iterate 2 refine Link.Reaches.store rfl ?_
    have branch : r 21 = r 19 ↔ n = 0 := by
      have depth : r 21 = n+1 := active.levels.trans depthEq
      have one : r 19 = 1 := out.one rfl
      omega
    by_cases last : n = 0
    · rw [if_pos last,if_pos (branch.mpr last)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg last,if_neg (mt branch.mp last)]
    exact Link.Reaches.tail _ _ _ _
  have held : Active domain v u pc (commit a (base v)) d depth := by
    unfold u r firstAdvanceRegs firstSizeRegs
    iterate 7 refine Active.put ?_ _ _ (by decide)
    exact active.keep (Held.refl _) commit.keep
  have slot : u 23 = successor idx d.cap :=
    (parentIndex (op := rv) r d.cap).trans (nextIndex index inside row.small)
  have src := commit.node space out.result
  by_cases last : n = 0
  · rw [if_pos last] at prep
    rw [afterPC,if_pos last]
    exact ⟨_,u,prep,held,slot,src,fun h => (h last).elim⟩
  rw [if_neg last] at prep
  rw [afterPC,if_neg last]
  have next := prep.then_tail image (by decide) (code.loop rv u)
  have count : rv.plus (u 21) (2^64-1) = n := by
    rw [held.levels,depthEq]
    change (n+1+(2^64-1))%2^64 = _
    omega
  have dest : rv.plus (u 2) 33 = base v+33 := by rw [held.sp,space.addr (by decide)]
  have fields (op : Alu) (r : Registers) :
      let q := loopRegs op r
      q 23 = r 23 ∧ q 18 = r 18 ∧ q 24 = r 24 ∧ q 25 = op.plus (r 21) (2^64-1) ∧
        q 26 = op.plus (r 2) 33 ∧ q 27 = op.plus 0 32 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨ka,b,c,d',e,f⟩ := fields rv u
  have ready : Active domain v (loopRegs rv u) pc (commit a (base v)) d depth := by
    unfold loopRegs
    iterate 3 refine Active.put ?_ _ _ (by decide)
    exact held
  exact ⟨_,loopRegs rv u,next,ready,ka.trans slot,src,fun _ =>
    ⟨b.trans out.seed,c.trans table,d'.trans count,e.trans dest,f⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
