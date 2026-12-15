import RegScript.NanoPresentedPins
import RegScript.NanoDirectoryMachine
import RegScript.NanoRecordLayout

namespace RegScript.NanoBase.PresentedDirectory
open CandidateProbe

/-- The release expansion bound fixes the directory backing capacity
before either candidate is authenticated. -/
def capacity (s : PresentedFrame.Shape) := CandidatePorts.capacity s.candidate
def size (s : PresentedFrame.Shape) := PresentedFrame.size s + DirectoryMachine.size (capacity s)
def source (s : PresentedFrame.Shape) := Product.left (PresentedFrame.size s) (DirectoryMachine.size (capacity s))
def directory (s : PresentedFrame.Shape) := Product.right (PresentedFrame.size s) (DirectoryMachine.size (capacity s))

private def gather (dst : Layout w m) (lanes : Fin w → Source n) : Body (n+m) :=
  (Product.left n m).load ((Product.right n m).inside dst) lanes (List.finRange w)

private theorem gather_eq (dst : Layout w m) (lanes : Fin w → Source n) (a : Frame n) (b : Frame m) :
    run (gather dst lanes) (Product.pack a b) =
      some (Product.pack a (dst.put b (fun i => (lanes i).read a))) := by
  have apart (i : Fin n) : ((Product.right n m).inside dst).localPin ((Product.left n m).pin i) = none := by
    simp [Layout.inside,Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]
  rw [gather,Layout.load_all _ _ apart,Product.left_get,Layout.inside_put,Product.right_get,Product.right_put]

private theorem groups (a : Frame n) (b : Frame m) (d : Layout w m) (r t u : Layout 32 m)
    (bs : Fin w → Source n) (l p c : Fin 32 → Source n) :
    run (.seq (gather d bs) (.seq (gather r l) (.seq (gather t p) (gather u c)))) (Product.pack a b) =
      some (Product.pack a (u.put (t.put (r.put (d.put b (fun i => (bs i).read a))
        (fun i => (l i).read a)) (fun i => (p i).read a)) (fun i => (c i).read a))) := by
  rw [run,gather_eq,Option.bind_some,run,gather_eq,Option.bind_some,run,gather_eq,Option.bind_some,gather_eq]

private theorem joined (first : Body n) (valid : Fin n) (bridge : Body (n+m)) (last : Body m)
    (seed : Frame n → Frame m → Frame m)
    (wire : ∀ a b, run bridge (Product.pack a b) = some (Product.pack a (seed a b)))
    (a : Frame n) (b : Frame m) :
    run (.seq ((Product.left n m).link first) (.branch ((Product.left n m).pin valid) (.seq bridge ((Product.right n m).link last)) .reject)) (Product.pack a b) =
      (run first a).bind (fun x => if x valid then (run last (seed x b)).map (Product.pack x) else none) := by
  rw [run,Product.run_left]
  cases result : run first a with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Option.bind_some,run,Product.pack_left]
    cases x valid <;> simp only [Bool.false_eq_true,if_false,if_true,wire,Option.bind_some,Product.run_right]

private def byteLane (s : PresentedFrame.Shape) (i : Fin (8*capacity s)) : Source (PresentedFrame.size s) :=
  .pin (PresentedFrame.programBytePin s ⟨i.val/8,by
    have div : i.val/8 < capacity s := by have := i.isLt; omega
    exact Nat.lt_of_lt_of_le div (Nat.min_le_left ..)⟩ ⟨i.val%8,Nat.mod_lt _ (by decide)⟩)

private def lengthLane (s : PresentedFrame.Shape) (i : Fin 32) : Source (PresentedFrame.size s) :=
  .pin (PresentedFrame.programLengthPin s ⟨i.val,by have := i.isLt; omega⟩)
private def cursorLane (s : PresentedFrame.Shape) (i : Fin 32) : Source (PresentedFrame.size s) :=
  .pin (PresentedFrame.directoryPin s i)
private def bankLane (s : PresentedFrame.Shape) (i : Fin 32) : Source (PresentedFrame.size s) :=
  if h : i.val < 7 then .pin (PresentedFrame.headerPin s ⟨28+i.val,by omega⟩) else .literal false

private def copyInputs (s : PresentedFrame.Shape) : Body (size s) :=
  let c := capacity s
  .seq (gather (DirectoryMachine.bytes c) (byteLane s))
    (.seq (gather (DirectoryMachine.words c DirectoryMachine.live) (lengthLane s))
      (.seq (gather (DirectoryMachine.words c DirectoryMachine.position) (cursorLane s))
        (gather (DirectoryMachine.words c DirectoryMachine.banks) (bankLane s))))

def seeded (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (f : Frame (DirectoryMachine.size (capacity s))) :=
  let c := capacity s
  let bs := (DirectoryMachine.bytes c).put f (fun i => (byteLane s i).read a)
  let live := (DirectoryMachine.words c DirectoryMachine.live).put bs (fun i => (lengthLane s i).read a)
  let pos := (DirectoryMachine.words c DirectoryMachine.position).put live (fun i => (cursorLane s i).read a)
  (DirectoryMachine.words c DirectoryMachine.banks).put pos (fun i => (bankLane s i).read a)

private theorem copy_eq (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (b : Frame (DirectoryMachine.size (capacity s))) :
    run (copyInputs s) (Product.pack a b) = some (Product.pack a (seeded s a b)) :=
  groups a b (DirectoryMachine.bytes _) (DirectoryMachine.words _ DirectoryMachine.live)
    (DirectoryMachine.words _ DirectoryMachine.position) (DirectoryMachine.words _ DirectoryMachine.banks)
    (byteLane s) (lengthLane s) (cursorLane s) (bankLane s)

/-- The raw/4HALF selector and the directory share physical pins.
The external input contains only the original witness and spent script. -/
def body (s : PresentedFrame.Shape) : Body (size s) :=
  .seq ((source s).link (PresentedFrame.body s))
    (.branch ((source s).pin (PresentedFrame.headerPin s 36))
      (.seq (copyInputs s) ((directory s).link (DirectoryMachine.body (capacity s)))) .reject)

theorem body_eq (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s)) (b : Frame (DirectoryMachine.size (capacity s))) :
    run (body s) (Product.pack a b) = (run (PresentedFrame.body s) a).bind (fun auth =>
      if auth (PresentedFrame.headerPin s 36) then
        (run (DirectoryMachine.body (capacity s)) (seeded s auth b)).map (Product.pack auth) else none) :=
  joined (PresentedFrame.body s) (PresentedFrame.headerPin s 36) (copyInputs s) (DirectoryMachine.body (capacity s))
    (seeded s) (copy_eq s) a b

theorem invalid_header (s : PresentedFrame.Shape) (a : Frame (PresentedFrame.size s))
    (b : Frame (DirectoryMachine.size (capacity s))) (g : Frame (PresentedFrame.size s))
    (ran : run (PresentedFrame.body s) a = some g) (bad : PresentedFrame.observe s g = none) :
    run (body s) (Product.pack a b) = none := by
  have validity := PresentedFrame.header_valid s g
  rw [bad] at validity
  rw [body_eq,ran,Option.bind_some,←validity]; rfl

end RegScript.NanoBase.PresentedDirectory
