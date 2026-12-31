import Zstd.Paged.ABIEntry

/-! On visitor success each delivery is the exact, non-padded page
    slice. The final backing memory is the replay of all logical bytes,
    including when the visitor pointer is null. Planning invokes no
    visitor and returns one exact last-use value per page. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier Decode
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def pageSlices (bytes : List UInt8) : List Delivery :=
  (List.range (pages bytes.length)).map fun i =>
    ⟨i*2048,(bytes.drop (i*2048)).take 2048⟩

def VisitResult (domain : Nat → Prop) (v : Registers) (m : RAM) (pc : Nat)
    (body : List Byte) (result : Option (List UInt8)) (s : Cpu) (ds : List Delivery) :=
  match result with
  | none => ∃ z, Returned text domain v pc 0 z s
  | some bytes => ∃ z, Returned text domain v pc 1 z s ∧ bytes.length = v 14 ∧
    ds = (if v 15 = 0 then [] else pageSlices bytes) ∧
    ∃ p, Zstd.Native.readPrefix body = some p ∧ ∀ i, i < 131072 →
      z (v 13 + i) = Zstd.Physical.replay (Zstd.pageSlot Zstd.bitRead (pack p.tape))
        (seedBytes v m) (Zstd.memory bytes.toArray) bytes.length i

def PlanResult (domain : Nat → Prop) (v : Registers) (pc : Nat)
    (result : Option (List Nat)) (s : Cpu) :=
  match result with
  | none => ∃ z, Returned text domain v pc 0 z s
  | some values => ∃ z, Returned text domain v pc 1 z s ∧
    values = (List.range (pages (v 14))).map (fun i => readLE z 2 (v 15+2 * i))

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {p : Zstd.Prefix} {frame work : Nat} {o : Output}
  {prior : Zstd.SeqState} {tree : Option Zstd.Huffman}

theorem Output.pageSlices (o : Output) (bytes : Zstd.Bytes) (last : bytes.size = o.size) :
    o.stream (Zstd.memory bytes) bytes.size =
      if o.visit = 0 then [] else Paged.pageSlices bytes.toList := by
  by_cases disabled : o.visit = 0
  · simp [Output.stream,disabled]
  simp only [Output.stream,if_neg disabled,Output.finished,if_pos last,
    Paged.pageSlices,Array.length_toList,pages]
  apply List.map_congr_left
  intro i present
  dsimp only [Output.report]
  congr 1
  apply List.ext_getElem (by simp [last])
  intro j hj _
  simp only [List.length_map,List.length_range] at hj
  have ix : i*2048+j < bytes.size := by omega
  simp [Zstd.memory,Array.getElem?_eq_getElem ix]

theorem ThroughPages.disabled {visit arg : Nat} {post : Cpu → List Delivery → Prop}
    (run : ThroughPages domain visit arg post s) (zero : visit = 0) :
    Link.ThroughMemory text domain (fun t => post t []) s := by
  induction run with
  | done h => exact .done h
  | memory path _ ih => exact path.bind ih
  | call _ h _ _ =>
    have eq := h.handler
    unfold address origin at eq
    omega

theorem visit (entry : Ready s v (ptr ZstdPC.paged)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : Memory domain .visit v m body) (exec : Executes domain .visit v m body) :
    ThroughPages domain (v 15) (v 16)
      (VisitResult domain v m pc body ((response .visit v body).map (·.output.toList))) s := by
  apply (h.execute exec entry ram link).map
  intro final ds res
  cases eq : response .visit v body <;> rw [eq] at res
  · exact res
  obtain ⟨w,p,read,z,done,size,hist,stream,_⟩ := res
  refine ⟨z,done,by simpa using size,?_,p,read,?_⟩
  · rw [stream,(output .visit v w p).pageSlices _ size]
    rfl
  intro i hi
  have buf := hist.buffer i hi
  rw [Decode.slot] at buf
  simp only [Array.toArray_toList,Array.length_toList]
  exact buf

theorem plan (entry : Ready s v (ptr ZstdPC.plan)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : Memory domain .plan v m body) (exec : Executes domain .plan v m body) :
    Link.ThroughMemory text domain (PlanResult domain v pc ((response .plan v body).map
      (fun r => (List.range (pages (v 14))).map (Zstd.Native.lastUse r.trace)))) s := by
  apply ((h.execute exec entry ram link).disabled rfl).map
  intro final res
  cases eq : response .plan v body <;> rw [eq] at res
  · exact res
  obtain ⟨_,_,_,z,done,_,_,_,marked⟩ := res
  refine ⟨z,done,?_⟩
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range,pages] at hi
  exact (marked rfl i (by omega)).symm

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
