import Zstd.Huffman.QueueSite

/-! At each visit the remaining request is split at the current quota.
    A nonterminal visit consumes a whole stream. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {ptr idx width frame work lo hi dst n base left next fuel : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {seg : Segment}
  {input old output : ByteArray}

variable {site : Site} {b : RAM} {middle : ByteArray}

private theorem Traverse.append {result : Option (ByteArray × List Segment)}
    (first : site.kept u v) (span : site.view u 9+92 ≤ site.view u 10)
    (fit : n ≤ site.view u 8)
    (ptr : site.view v 9 = site.view u 9) (frm : site.view v 18 = site.view u 18)
    (dst : site.view v 10 = site.view u 10+n) (req : site.view v 8 = site.view u 8-n)
    (bytes : Appended old middle a (site.view u 10) n)
    (stable : Untouched (site.view u 9) (site.view u 10) n m a)
    (tail : Traverse site domain s v a work lo hi tree width middle result) :
    Traverse site domain s u m work lo hi tree width old result := by
  obtain ⟨k,w,b,second,same,answer⟩ := tail
  rw [ptr,dst,req] at same
  refine ⟨k,w,b,site.trans first second,
    fun i desc output => (same i desc (by omega)).trans (stable i desc (by omega)),?_⟩
  cases result with
  | none => exact answer
  | some p =>
    obtain ⟨out,rest⟩ := p
    obtain ⟨flag,more,queue,back⟩ := answer
    rw [ptr,frm] at queue
    rw [dst,req] at more
    have all := bytes.join more (fun i bound => same _ (by omega) (by omega))
    rw [Nat.add_sub_of_le fit] at all
    exact ⟨flag,all,queue,back⟩

private theorem copy_slot (eq : seg = stream tree input left seg.available)
    (small : tree.log ≤ 11) (old : ByteArray) (count : Nat) :
    let n := min count seg.available
    copy old count (seg :: ss) =
      (partRead (Zstd.prepareTable tree.runs) tree.log input left old count seg.available).bind
        (fun result => copy result.2 (count-n)
          (pendingStreams tree input result.1 (seg.available-n) ss)) := by
  rw [eq]
  exact copy_cons small old count seg.available

theorem Visits.traverse (visit : Visits site domain) (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel site.entry u m)
    (q : Queue domain m (site.view u 9) (site.view u 18) work lo hi tree idx width ss)
    (out : Targets domain (site.view u 9) (site.view u 18) work lo hi (site.view u 10)
      (site.view u 8))
    (ready : site.ready u m) (avail : site.view u 17 = quota ss)
    (live : 0 < site.view u 8) (fits : site.view u 8 ≤ remaining ss) :
    Traverse site domain s u m work lo hi tree width old (copy old (site.view u 8) ss) := by
  induction ss generalizing u m old idx fuel with
  | nil => simp [remaining] at fits; omega
  | cons seg ss ih =>
    obtain ⟨p,input,left,slot,eq,_⟩ := q.slots.head
    let n := min (site.view u 8) seg.available
    have take : n ≤ seg.available := Nat.min_le_right _ _
    have less : n ≤ site.view u 8 := Nat.min_le_left _ _
    have span := out.slice 0 n (by omega)
    rw [Nat.add_zero] at span
    have run := visit old hit q.codes (q.cursor slot) (q.space slot span) ready avail
      (q.live (by omega)) live (Nat.lt_of_le_of_lt fits q.bound)
    rw [copy_slot eq q.codes.short]
    cases e : partRead (Zstd.prepareTable tree.runs) tree.log input left old
        (site.view u 8) seg.available with
    | none =>
      rw [e] at run
      obtain ⟨k,v,a,keep,stable,flag,path⟩ := run
      exact ⟨k,v,a,keep,fun i l h => stable.keep slot.valid i l (by omega),flag,path⟩
    | some p =>
      obtain ⟨next,buf⟩ := p
      rw [e] at run
      obtain ⟨k,v,a,keep,done,bytes,go⟩ := run
      have stable := done.outside.keep slot.valid
      obtain ⟨av,len,later⟩ := q.update slot span done take
      rw [Option.bind_some]
      by_cases last : site.view u 8 = n
      · rw [if_pos last] at go
        obtain ⟨rest,copied,final⟩ := later.zero buf
        rw [show site.view u 8-min (site.view u 8) seg.available = 0 by omega,copied]
        rw [show min (site.view u 8) seg.available = site.view u 8 from last.symm] at bytes stable
        exact ⟨k,v,a,keep,stable,go.1,bytes,⟨_,final⟩,go.2⟩
      rw [if_neg last] at go
      obtain ⟨ready',req,ptr,dst,frm,nextAv,path⟩ := go
      have empty : seg.available-min (site.view u 8) seg.available = 0 := by omega
      simp only [n,pendingStreams,empty,↓reduceIte] at av len later nextAv ⊢
      have targets := out.slice n (site.view u 8-n) (by omega)
      rw [← req,← dst,← ptr,← frm] at targets
      rw [← ptr,← frm] at later
      have tail := ih buf path later targets ready' (nextAv.trans av.symm) (by omega) (by omega)
      rw [req] at tail
      exact Traverse.append keep out.stack less ptr frm dst req bytes stable tail

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
