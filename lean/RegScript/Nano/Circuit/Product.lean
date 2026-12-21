import RegScript.Nano.Control.Link

namespace RegScript.NanoBase.Product

def pack (a : Frame n) (b : Frame m) : Frame (n+m) := fun j =>
  if h : j.val < n then a ⟨j.val,h⟩ else b ⟨j.val-n,by have := j.isLt; omega⟩

def left (n m : Nat) : Layout n (n+m) := Layout.slice 0 (by omega)
def right (n m : Nat) : Layout m (n+m) := Layout.slice n (by omega)

@[simp] theorem pack_left (a : Frame n) (b : Frame m) (i : Fin n) : pack a b ((left n m).pin i) = a i := by
  simp [pack,left,Layout.slice,i.isLt]

@[simp] theorem pack_right (a : Frame n) (b : Frame m) (i : Fin m) : pack a b ((right n m).pin i) = b i := by
  simp [pack,right,Layout.slice,show ¬n+i.val<n by omega]

@[simp] theorem left_get (a : Frame n) (b : Frame m) : (left n m).get (pack a b) = a := funext (pack_left a b)
@[simp] theorem right_get (a : Frame n) (b : Frame m) : (right n m).get (pack a b) = b := funext (pack_right a b)

@[simp] theorem left_put (a x : Frame n) (b : Frame m) : (left n m).put (pack a b) x = pack x b := by
  funext j
  by_cases h : j.val < n <;> simp [pack,left,Layout.slice,Layout.put,h]

@[simp] theorem right_put (a : Frame n) (b x : Frame m) : (right n m).put (pack a b) x = pack a x := by
  funext j
  by_cases h : j.val < n <;> simp [pack,right,Layout.slice,Layout.put,h,Nat.le_of_not_gt,Nat.not_le_of_gt]

theorem run_left (p : Body n) (a : Frame n) (b : Frame m) :
    run ((left n m).link p) (pack a b) = (run p a).map (fun x => pack x b) := by rw [Layout.link_eq,left_get]; cases run p a <;> simp

theorem run_right (p : Body m) (a : Frame n) (b : Frame m) :
    run ((right n m).link p) (pack a b) = (run p b).map (pack a) := by rw [Layout.link_eq,right_get]; cases run p b <;> simp

private def write (v : Frame n) : List (Fin n) → Body n
  | [] => .skip
  | i::xs => .seq (.literal i (v i)) (write v xs)

private theorem writes (v f : Frame n) (xs : List (Fin n)) :
    run (write v xs) f = some (fun i => if i ∈ xs then v i else f i) := by
  induction xs generalizing f with
  | nil => simp [write,run]
  | cons i xs ih =>
    simp only [write,run,Option.bind_some,ih,Option.some.injEq]
    funext k
    by_cases same : k=i <;> by_cases mem : k∈xs <;> simp [same,mem]

def constant (v : Frame n) := write v (List.finRange n)

@[simp] theorem constant_eq (v f : Frame n) : run (constant v) f = some v := by
  simp only [constant,writes,List.mem_finRange,if_true]

end RegScript.NanoBase.Product
