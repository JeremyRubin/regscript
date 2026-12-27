import ExecHashPathState
import ExecHashPathPrepare
import ExecHashPathOrder
import ExecSliceProgram

/-! The descriptor order uses the old index. The address in the
  request uses the parent index, after shifting away that parity bit. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start fuel index width size depth h : Nat}
  {svc : Link.Services} {pre node siblings : Bytes} {p q sib table : Nat}

def levelParts (pre : Bytes) (width h index size : Nat) (node siblings : Bytes) : List Bytes :=
  let sibling := (siblings.drop (h*size)).take size
  [pre,VM.bigEndian (h+1) width,VM.bigEndian (index/2) width,
    if index%2 = 0 then node else sibling, if index%2 = 0 then sibling else node]

private theorem PathData.siblingAt
    (data : PathData domain svc v pc table m pre siblings p sib width size depth)
    (saved : PathSaved v z m) (inside : h < depth) :
    let xs := (siblings.drop (h*size)).take size
    xs.length = size ∧ SourceOp.Borrow domain z (sib+h*size) xs ∧
      (sib+h*size+xs.length ≤ base v+152 ∨ base v+184 ≤ sib+h*size) := by
  have := data.stack.top
  have fit : h*size+size ≤ siblings.length := by
    rw [data.length,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ inside
  have safe : sib+siblings.length ≤ base v ∨ v 2 ≤ sib := by
    rcases data.siblingSafe with low | high | empty
    · exact .inl low
    · exact .inr high
    have := data.positive
    rw [empty,List.length_nil] at fit
    omega
  have len : ((siblings.drop (h*size)).take size).length = size := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  refine ⟨len,(SliceOp.borrowSpan data.siblingBytes fit).keep ?_,by omega⟩
  exact fun j lo hi => saved j (by omega) (by omega) (by omega) (by omega)

theorem PathLoopCode.request (code : PathLoopCode (loadLinked text 0) start)
    (addr : PathAddressCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+376) w a)
    (live : PathLevel domain v w pc a index width size depth (h+1))
    (data : PathData domain svc v pc table m pre siblings p sib width size depth)
    (cur : PathCurrent domain v m a width size node)
    (inside : h < depth) (fits : index < 2^64) :
    ∃ n t z, PathLevel domain v t pc z (index/2) width size depth (h+1) ∧
      PathSaved v z m ∧ Rounds.Counter z (base v+88) width ∧
      Link.DigestInput domain z (base v+184) (base v+152)
        (levelParts pre width h index size node siblings) ∧
      Link.AtPC text domain s n (start+404) t z := by
  have := data.stack.top
  have := data.high
  have := data.limit
  have ptr : readLE a 8 (base v+104) = sib := by
    refine (read_same _ _ ?_).trans data.siblingsPtr
    exact fun j lo hi => cur.saved j (by omega) (by omega) (by omega) (by omega)
  obtain ⟨q,seed,len,bytes,away⟩ := cur.node
  obtain ⟨_,_,r,placed,same,left,leftLen,right,rightLen,next⟩ :=
    code.order image hit live ptr seed len inside data.limit data.bound
      (by rw [← data.length]; exact data.siblingBytes.room)
  have counter : Rounds.Counter r (base v+88) width :=
    cur.counter.keep (fun i lo hi => same i (by omega))
  obtain ⟨n,t,z,ready,kept,count,height,address,call⟩ :=
    code.prepare addr image next placed counter data.low data.high (by omega) fits
  have saved : PathSaved v z m := by
    intro j low out digest endAt
    exact (kept j (by omega)).trans ((same j endAt).trans (cur.saved j low out digest endAt))
  have original : SourceOp.Borrow domain z q node :=
    bytes.keep (fun j lo hi => (kept j (by omega)).trans (same j (by omega)))
  have word (off : Nat) (lo : 232 ≤ off) :
      readLE z 8 (base v+off) = readLE r 8 (base v+off) :=
    read_same _ _ (fun j lo' hi => kept j (by omega))
  have head := data.prefix saved height address
  obtain ⟨sizeEq,sibling,safe⟩ := data.siblingAt saved inside
  refine ⟨n,t,z,ready,saved,count,?_,call⟩
  unfold levelParts
  dsimp only
  by_cases even : index%2 = 0
  · simp only [if_pos even] at left right ⊢
    exact head.level data.stack
      ⟨q,(word 232 (by decide)).trans left,
        (word 240 (by decide)).trans (leftLen.trans cur.len.symm),original,by omega⟩
      ⟨_,(word 248 (by decide)).trans right,
        (word 256 (by decide)).trans (rightLen.trans sizeEq.symm),sibling,by omega⟩
  simp only [if_neg even] at left right ⊢
  exact head.level data.stack
    ⟨_,(word 232 (by decide)).trans left,
      (word 240 (by decide)).trans (leftLen.trans sizeEq.symm),sibling,by omega⟩
    ⟨q,(word 248 (by decide)).trans right,
      (word 256 (by decide)).trans (rightLen.trans cur.len.symm),original,by omega⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
