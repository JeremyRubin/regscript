import RegScript.Nano.FourH.Alphabet
import RegScript.Nano.Circuit.Wiring

namespace RegScript.NanoBase.Auth.Stream
open BankProgram WordFrame

abbrev Region (n lim frame : Nat) := Layout (rows (Groups.capacity n lim)*64) frame

private def noPins (frame : Nat) : Layout 0 frame := Layout.slice 0 (by omega)

def init (region : Layout n frame) (values : Frame n) : Body frame :=
  (noPins frame).load region (fun i => .literal (values i)) (List.finRange n)

theorem init_eq (region : Layout n frame) (values : Frame n) (f : Frame frame) :
    run (init region values) f = some (region.put f values) := by
  exact Layout.load_all _ _ (fun i => Fin.elim0 i) _ _

/-- Populate a private alphabet from the parsed widths. Every following
symbol read addresses the counts and stable rows written by the
classifier in this same frame. The region can contain arbitrary data
on entry. -/
def book (region : Region n lim frame) (raw : Fin (8*bytes) → Fin frame) (ws : Array Nat)
    (next : Reader frame Nat → Body frame) : Body frame :=
  if shape : ws.size = n then
    .seq (init region (shape ▸ Groups.initial ws lim))
      (GroupedSymbol.build region (next (symbol (GroupedSymbol.wiring region raw) n)))
  else .reject

theorem book_eq (bs : ByteArray) (region : Region n lim frame) (raw : Fin (8*bs.size) → Fin frame) (f : Frame frame)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val) (offRaw : ∀ p, region.localPin (raw p) = none)
    (ws : Array Nat) (dims : ws.size = n) (small : ws.all (fun w => w < 2^64))
    (size : n < 2^64) (limit : 2*2^lim < 2^64)
    (next : Reader frame Nat → Body frame) (value : FourHWire.Code → Option α) (observe : Frame frame → α)
    (use : ∀ s g, FourHWire.codeTable ws lim = some g →
      GroupedSymbol.Represents (bs := bs) (GroupedSymbol.wiring region raw) g (region.put f s) →
      Correct bs (region.put f s) (symbol (GroupedSymbol.wiring region raw) n) (FourHWire.symbol g) →
      (run (next (symbol (GroupedSymbol.wiring region raw) n)) (region.put f s)).map observe = value g) :
    (run (book region raw ws next) f).map observe = (FourHWire.codeTable ws lim).bind value := by
  subst n
  unfold book
  rw [dif_pos rfl,run,init_eq,Option.bind_some]
  let first := region.put f (Groups.initial ws lim)
  have source (p) : first (raw p) = Symbol.bitAt bs p.val := by simp [first,Layout.put,offRaw,input]
  have ready : Groups.Holds ws lim 0 (Array.replicate (lim+1) #[]) (region.get first) := by
    simpa only [first,Layout.get_put] using Groups.start ws lim small
  apply GroupedSymbol.build_eq ws lim region first raw offRaw source ready size limit
  intro g s built rep
  have fresh : region.put first s = region.put f s := Layout.put_put ..
  rw [fresh] at rep ⊢
  apply use s g built rep
  rw [←boundedSymbol_eq ws lim g built rep.shape]
  exact symbol_eq bs _ _ g rep ws.size

theorem preserveBook (bs : ByteArray) (region : Region n lim frame) (other : Layout k frame)
    (raw : Fin (8*bs.size) → Fin frame) (f : Frame frame) (s : Frame k) (g : FourHWire.Code)
    (rep : GroupedSymbol.Represents (bs := bs) (GroupedSymbol.wiring region raw) g f)
    (offBook : ∀ j, other.localPin (region.pin j) = none) (offRaw : ∀ p, other.localPin (raw p) = none) :
    GroupedSymbol.Represents (bs := bs) (GroupedSymbol.wiring region raw) g (other.put f s) := by
  have keep (keys : List (Fin (rows (Groups.capacity n lim)*64))) :
      address (keys.map region.pin) 0 (other.put f s) = address (keys.map region.pin) 0 f := by
    simp [address, List.foldl_map,Layout.put,offBook]
  exact ⟨rep.shape,fun p => by change other.put f s (raw p) = _; simpa [Layout.put,offRaw,GroupedSymbol.wiring] using rep.raw p,
    fun w => (keep _).trans (rep.count w),rep.bound,fun w i h => (keep _).trans (rep.entry w i h)⟩

end RegScript.NanoBase.Auth.Stream
