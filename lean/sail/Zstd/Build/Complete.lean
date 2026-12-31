import Zstd.Build.Row
import Zstd.Build.Memory
import Zstd.Build.Placed

/-! Run the last loop over the placed symbols. The count of remaining
    rows bounds every live counter, including after an increment. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Zstd.BuildFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Verifier

variable {domain : Nat → Prop} {w t : Registers} {log fuel pc : Nat} {freq : List Int}
  {s : Cpu} {m : RAM} {next : Array Nat} {out : Array Zstd.Entry} {symbols : List Nat}

private theorem remaining {x state : Nat} (live : Live log next (x :: symbols))
    (found : next[x]? = some state) :
    Live log (next.setIfInBounds x (state+1)) symbols := by
  have idx := (Array.getElem?_eq_some_iff.mp found).choose
  intro y mem
  obtain ⟨n,read,pos,bound⟩ := live y (List.mem_cons_of_mem x mem)
  simp only [List.length_cons] at bound
  by_cases eq : x = y
  · subst y
    have same := Option.some.inj (found.symm.trans read)
    exact ⟨state+1,by simp [idx],by omega,by omega⟩
  exact ⟨n,by simpa [eq] using read,pos,by omega⟩

private theorem Frame.complete (h : Frame domain w log freq)
    (state : RowState w t log out.size) (size : out.size + symbols.length = 2^log)
    (shape : next.size = freq.length) (live : Live log next symbols)
    (data : Symbols w m out.size symbols) (counts : Counters w m next) (made : Entries w m out)
    (hit : Link.AtPC text domain s fuel (if out.size = 2^log then ZstdPC.buildFse+107 else ZstdPC.buildFse+98) t m) :
    ∃ k u a result, k ≤ 37 * symbols.length ∧ Preserved (put w 2 (sp w)) u ∧
      Link.AtPC text domain s (fuel+k) (ZstdPC.buildFse+107) u a ∧ Outside w log m a ∧
      forIn symbols (next,out) (reference log) = some result ∧
      Entries w a result.2 ∧ result.2.size = 2^log := by
  induction symbols generalizing t m next out fuel with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at size
    rw [if_pos size] at hit
    exact ⟨0,t,m,(next,out),by simp,state.kept,hit,fun _ _ _ => rfl,rfl,made,size⟩
  | cons x xs ih =>
    obtain ⟨n,found,pos,bound⟩ := live x List.mem_cons_self
    simp only [List.length_cons] at size bound
    have inside : out.size < 2^log := by omega
    have idx : x < freq.length := by
      rw [← shape]; exact (Array.getElem?_eq_some_iff.mp found).choose
    have symbol : readLE m 1 (sym w out.size) = x := data 0 x rfl
    have rest : Symbols w m (out.size+1) xs := by
      intro i y eq
      rw [Nat.add_assoc,Nat.add_comm 1 i]
      exact data (i+1) y eq
    have limit : n < 2 * 2^log := by omega
    rw [if_neg (by omega)] at hit
    obtain ⟨j,r,bj,ready,step⟩ := h.row state inside idx pos limit symbol (counts _ _ found) hit
    have after := h.rowEntries inside idx rfl symbol made pos limit
    let bits := log - n.log2
    let written := out.push ⟨n * 2^bits - 2^log,x,bits⟩
    have len : written.size = out.size+1 := Array.size_push ..
    have placed := h.rowSymbols (i := out.size) (state := n) (by omega) idx rest
    rw [← len] at placed ready step
    obtain ⟨k,u,a,result,bk,kept,final,keep,eq,rows,total⟩ :=
      ih ready (by omega) (by simp [shape]) (remaining live found) placed
        (h.rowCounters inside shape found limit counts) after step
    refine ⟨j+k,u,a,result,by rw [List.length_cons]; omega,kept,
      by rw [← Nat.add_assoc]; exact final,(h.rowOutside inside idx).trans keep,?_,rows,total⟩
    simp only [List.forIn_cons,reference,found,pure,bind,Option.bind_some]
    exact eq

theorem Frame.finish (h : Frame domain w log freq) (fixed : Fixed w t log)
    (link : w 1 = address pc)
    (counts : Counters w m (freq.map Int.natAbs).toArray)
    (data : Symbols w m 0 (tableSymbols log freq).toList)
    (size : (tableSymbols log freq).size = 2^log)
    (live : Live log (freq.map Int.natAbs).toArray (tableSymbols log freq).toList)
    (hit : Link.AtPC text domain s fuel (ZstdPC.buildFse+53) t m) :
    ∃ k u a result, Preserved w u ∧ Link.AtPC text domain s (fuel+k) pc u a ∧
      Outside w log m a ∧ forIn (tableSymbols log freq) ((freq.map Int.natAbs).toArray,#[])
        (reference log) = some result ∧ Entries w a result.2 ∧ result.2.size = 2^log := by
  obtain ⟨r,step,head⟩ := h.rows fixed hit
  obtain ⟨n,v,a,result,_,kept,done,keep,eq,rows,total⟩ := h.complete (out := #[]) step
    (by simp [size]) (by simp) live data counts (by intro i e read; simp at read)
    (by rw [if_neg (show (#[] : Array Zstd.Entry).size ≠ 2^log by have := Nat.two_pow_pos log; simp; omega)]; exact head)
  obtain ⟨u,abi,ret⟩ := h.ret kept link done
  rw [Array.forIn_toList] at eq
  exact ⟨15+n+2,u,a,result,abi,by rw [← Nat.add_assoc,← Nat.add_assoc]; exact ret,keep,eq,rows,total⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
