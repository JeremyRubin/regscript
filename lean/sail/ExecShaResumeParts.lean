import ExecShaResumeInput

/-! Fold all descriptors into the saved state without a per-call byte limit. Both prefix and payload transitions check the intrinsic SHA count bound. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}
  {base : RAM} {n table ret : Nat}
  {out : Option Bytes}

abbrev push := Extensions.StreamingSha.extend

def payload (framed : Bool) (parts : List Bytes) :=
  (if framed then frameParts parts else parts).flatten

def outputBytes (finish : Bool) (st : Extensions.StreamingSha.State) :=
  if finish then digest st else encode st

def expected (st : Extensions.StreamingSha.State) (parts : List Bytes)
    (finish framed : Bool) : Option Bytes :=
  if st.count + (payload framed parts).length < 2^61 then
    some (outputBytes finish (push st (payload framed parts)))
  else none

theorem expected_eq (decoded : Extensions.StreamingSha.decode saved = some st) :
    Sha.result saved parts finish framed = expected st parts finish framed := by
  unfold Sha.result
  simp only [decoded]
  cases finish <;> cases framed <;> simp [expected,payload,guard,Extensions.StreamingSha.result,outputBytes]
  all_goals split <;> rfl

theorem payload_cons (framed : Bool) (xs : Bytes) (parts : List Bytes) :
    payload framed (xs::parts) = prefixBytes framed xs ++ (xs ++ payload framed parts) := by
  cases framed <;> simp [payload,prefixBytes,frameParts,List.append_assoc]

theorem push_count (st : Extensions.StreamingSha.State) (xs : Bytes) :
    (push st xs).count = st.count+xs.length := rfl

theorem expected_cons (st : Extensions.StreamingSha.State) (finish framed : Bool)
    (xs : Bytes) (parts : List Bytes) :
    expected st (xs::parts) finish framed =
      expected (push (push st (prefixBytes framed xs)) xs) parts finish framed := by
  simp only [expected,payload_cons,push_count,List.length_append,Nat.add_assoc]
  unfold push
  rw [extend_append,extend_append]

theorem expected_nil (ok : valid st) :
    expected st [] finish framed = some (outputBytes finish st) := by
  have empty : payload framed [] = [] := by cases framed <;> rfl
  rw [expected,empty,List.length_nil,Nat.add_zero,if_pos ok.1]
  unfold push
  rw [Update.short_extend _ _ (by have := ok.2; simp only [List.length_nil]; omega),
    List.append_nil,List.length_nil,Nat.add_zero]

def Emit (text : List Nat) (domain : Nat → Prop) (v : Registers)
    (pc start sp : Nat) (base : RAM) (finish : Bool) :=
  ∀ {s w m st fuel}, Link.AtPC text domain s fuel (start+201) w m →
    Live domain v w pc sp base m st → w 19 = sp+104 → valid st →
    Answer text domain s v pc base (some (outputBytes finish st))

theorem Code.streamLoop (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (sha : Update.Code (loadLinked text 0) update)
    (hit : Link.AtPC text domain s fuel (if parts.length ≠ 0 then start+164 else start+201) w m)
    (cur : Cursor domain v w pc sp base m st framed table parts.length)
    (data : Table domain v base table parts) (ok : valid st)
    (ro : Constants domain base) (fits : v 16 < 2^64)
    (emit : Emit text domain v pc start sp base finish) :
    Answer text domain s v pc base (expected st parts finish framed) := by
  induction parts generalizing table st w m s fuel with
  | nil =>
    rw [expected_nil ok]
    exact emit hit cur.toLive cur.pending ok
  | cons xs parts ih =>
    rw [if_pos (by simp)] at hit
    refine code.feedPrefix image sha hit cur data ok ro fits ?_ ?_
    · intro high
      rw [expected,payload_cons,List.length_append,if_neg (by omega)]
    intro b f t a next after remain enough
    have ok' := update_valid st (prefixBytes framed xs) ok enough
    refine code.feedItem image sha next after data remain ok'.1 ro fits ?_ ?_
    · intro high
      rw [expected,payload_cons,List.length_append,List.length_append,if_neg (by
        change 2^61 ≤ st.count+(prefixBytes framed xs).length+xs.length at high
        omega)]
    intro back g u z returned active room
    obtain ⟨_,cursor,recur⟩ := code.advance image returned active data
    rw [expected_cons]
    exact ih recur cursor data.tail (update_valid _ xs ok' room)

theorem Code.startLoop (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (sha : Update.Code (loadLinked text 0) update)
    (ready : Ready s w (ptr (start+157))) (cover : Covers s m domain)
    (live : Live domain v w pc sp base m st) (data : Table domain v base (v 12) parts)
    (count : w 9 = parts.length) (pending : w 19 = sp+104) (flags : v 15 = framed.toNat)
    (ok : valid st) (ro : Constants domain base) (fits : v 16 < 2^64)
    (emit : Emit text domain v pc start sp base finish) :
    Answer text domain s v pc base (expected st parts finish framed) := by
  let t := partsRegs w framed.toNat
  have current : Live domain v t pc sp base m st := live.put 8 _ (by decide)
  have check : Link.AtPC text domain s 2
      (if parts.length = 0 then start+201 else start+159) t m := by
    apply image.segment (by decide) ready cover
    rw [code.parts,live.ptr,live.stack.addr (by decide)]
    refine Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega))
      (live.params.framed.trans flags) ?_
    dsimp only
    rw [count]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases empty : parts.length = 0
  · rw [if_pos empty] at check
    rw [List.length_eq_zero_iff.mp empty,expected_nil ok]
    exact emit check current pending ok
  rw [if_neg empty] at check
  have := data.bound
  obtain ⟨u,cur,hit⟩ := code.enterTable image check current (framed := framed) rfl
    count pending (by omega)
  exact code.streamLoop image sha (fuel := 2+5) (by rw [if_pos empty]; exact hit)
    cur data ok ro fits emit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
