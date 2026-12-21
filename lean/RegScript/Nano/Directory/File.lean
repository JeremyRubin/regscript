import RegScript.Nano.Directory.Code

namespace RegScript.NanoBase.DirectoryFile
open CandidateProbe

@[ext] structure State (cap rows : Nat) where
  bytes : Vector UInt8 cap
  word : Fin rows → BitVec 32

def State.set (s : State cap rows) (r : Fin rows) (v : BitVec 32) : State cap rows :=
  {s with word := fun i => if i=r then v else s.word i}

structure Ports (cap rows frame : Nat) where
  data : Layout (8*cap) frame
  reg : Fin rows → Layout 32 frame
  separate : ∀ r t, r ≠ t → ∀ i, (reg r).localPin ((reg t).pin i) = none
  offData : ∀ r j, (reg r).localPin (data.pin j) = none

def dataPin (p : Ports cap rows n) (i : Fin cap) (j : Fin 8) :=
  p.data.pin ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

def view (p : Ports cap rows n) (f : Frame n) : State cap rows :=
  ⟨Vector.ofFn fun i => octet f (dataPin p i),fun r => bits ((p.reg r).get f)⟩

theorem data_eq (p : Ports cap rows n) (f : Frame n) (r : DirectoryCursor.Reader cap n)
    (same : r.data = p.data) : DirectoryCursor.Encoded r f (view p f).bytes := by
  intro i j
  rw [same]
  change _ = ((Vector.ofFn fun i => octet f (dataPin p i))[i.val]).toBitVec.getLsbD j.val
  rw [Vector.getElem_ofFn,octet_at]; rfl

theorem view_put (p : Ports cap rows n) (f : Frame n) (r : Fin rows) (v : Frame 32) :
    view p ((p.reg r).put f v) = (view p f).set r (bits v) := by
  have bytes : (view p ((p.reg r).put f v)).bytes = (view p f).bytes := by
    apply Vector.ext
    intro i hi
    simp only [view,Vector.getElem_ofFn]
    unfold octet
    congr 2
    funext j
    simp [dataPin,Layout.put,p.offData]
  have words : (view p ((p.reg r).put f v)).word = ((view p f).set r (bits v)).word := by
    funext t
    by_cases eq : r=t
    · subst t; simp [view,State.set,Layout.get_put]
    · have unchanged : (p.reg t).get ((p.reg r).put f v) = (p.reg t).get f := by
        funext j; simp [Layout.get,Layout.put,p.separate r t eq]
      simp [view,State.set,Ne.symm eq,unchanged]
  exact State.ext bytes words

def write (p : Ports cap rows n) (r : Fin rows) (src : Layout m n) (lanes : Fin 32 → Source m) :=
  src.load (p.reg r) lanes (List.finRange 32)

theorem write_eq (p : Ports cap rows n) (r : Fin rows) (src : Layout m n)
    (lanes : Fin 32 → Source m) (f : Frame n) (apart : ∀ i, (p.reg r).localPin (src.pin i) = none) :
    run (write p r src lanes) f = some ((p.reg r).put f (fun j => (lanes j).read (src.get f))) :=
  Layout.load_all _ _ apart _ _

/-- Copy a possibly sparse word; only the pins used by this word must
be outside the destination. This includes canonical ULEB value lanes. -/
def copy (dst : Layout w n) (source : Fin w → Fin n) : Body n :=
  (Layout.slice 0 (show 0+n≤n from by omega)).load dst (fun i => .pin (source i)) (List.finRange w)

theorem copy_eq (dst : Layout w n) (source : Fin w → Fin n) (f : Frame n)
    (separate : ∀ i, dst.localPin (source i) = none) :
    run (copy dst source) f = some (dst.put f (fun i => f (source i))) := by
  let allPins : Layout n n := .slice 0 (by omega)
  have id (j : Fin n) : allPins.pin j = j := Fin.ext (Nat.zero_add _)
  have sep (i : Fin w) (j : Fin n) (eq : (Source.pin (source i) : Source n) = .pin j) :
      dst.localPin (allPins.pin j) = none := by
    cases eq
    rw [id]; exact separate i
  have bound := Layout.load_sources allPins dst (fun i => .pin (source i)) sep f
  simpa only [copy,Source.read,Layout.get,id] using bound

theorem view_same (p : Ports cap rows n) (f g : Frame n)
    (data : ∀ i, g (p.data.pin i) = f (p.data.pin i))
    (register : ∀ r i, g ((p.reg r).pin i) = f ((p.reg r).pin i)) : view p g = view p f := by
  apply State.ext
  · apply Vector.ext
    intro i hi
    simp only [view,Vector.getElem_ofFn]
    unfold octet dataPin
    congr 2
    funext j
    exact data _
  · funext r
    apply congrArg bits
    funext i
    exact register r i

end RegScript.NanoBase.DirectoryFile
