import RegScript.Nano.Encoding.UlebPacket
import RegScript.Nano.Circuit.Wiring

namespace RegScript.NanoBase.DirectoryCursor
open Compile

/-- A byte array plus disjoint reusable scalar scratch. The address pins
are supplied by the caller and may include higher bits beyond the actual
buffer size. -/
structure Reader (cap frame : Nat) where
  data : Layout (8*cap) frame
  packet : Layout 56 frame
  disjoint : ∀ i, packet.localPin (data.pin i) = none

private def lane (cap pos : Nat) (j : Fin 56) : Source (8*cap) :=
  let row := j.val/8
  let bit := j.val%8
  if row < 5 then
    if h : pos+row < cap then .pin ⟨8*(pos+row)+bit,by have := Nat.mod_lt j.val (by decide : 0<8); omega⟩
    else .literal false
  else .literal (if row=6 then ((2^(min (cap-pos) 5)-1).toUInt8).toBitVec.getLsbD bit else false)

def Encoded (r : Reader cap n) (f : Frame n) (bytes : Vector UInt8 cap) :=
  ∀ (i : Fin cap) (j : Fin 8), r.data.get f ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩ =
    bytes[i].toBitVec.getLsbD j.val

private theorem gather_eq (r : Reader cap n) (f : Frame n) (bs : Vector UInt8 cap) (pos : Nat)
    (enc : Encoded r f bs) :
    (fun i => (lane cap pos i).read (r.data.get f)) = Uleb.Packet.inputFrame (bs.toList.drop pos) := by
  funext j
  let row := j.val/8
  let bit := j.val%8
  rw [Uleb.Packet.input_pin]
  change (lane cap pos j).read (r.data.get f) =
    (if row<5 then (bs.toList.drop pos)[row]?.getD 0 else if row=6 then
      (2^(min (bs.toList.drop pos).length 5)-1).toUInt8 else 0).toBitVec.getLsbD bit
  simp only [List.getElem?_drop, List.length_drop,Vector.length_toList]
  by_cases raw : row<5
  · by_cases avail : pos+row<cap
    · have val := enc ⟨pos+row,avail⟩ ⟨bit,Nat.mod_lt _ (by decide)⟩
      simpa [lane,row,bit,raw,avail,Source.read] using val
    · simp [lane,row,bit,raw,avail,Source.read]
  · by_cases last : row=6 <;> simp [lane,row,bit,raw,last,Source.read]

/-- Decode a u32 at a cursor held in frame pins, and keep its value
and consumed width in the same packet. Dispatch only copies up to five
source bytes. The single decoder body is shared by all offsets. -/
def body (r : Reader cap n) (cursor : List (Fin n)) : Body n :=
  .seq (selectRows (cap+1) (fun p => r.data.load r.packet (lane cap p) (List.finRange 56)) cursor 0)
    (r.packet.link Uleb.Packet.body)

theorem body_eq (r : Reader cap n) (cursor : List (Fin n)) (bs : Vector UInt8 cap)
    (f : Frame n) (enc : Encoded r f bs) :
    let pos := address cursor 0 f
    let tail := bs.toList.drop pos
    (run (body r cursor) f).map (fun next => (r.data.get next,Uleb.Packet.output (r.packet.get next))) =
      (ReleaseBatch.u32 tail).map (fun p => (r.data.get f,p.1,tail.length-p.2.length)) := by
  let pos := address cursor 0 f
  let tail := bs.toList.drop pos
  change _ = (ReleaseBatch.u32 tail).map _
  rw [body,run,selectRows_eq]
  by_cases fits : pos < cap+1
  · rw [if_pos fits,Layout.load_all _ _ r.disjoint,gather_eq _ _ bs _ enc,Option.bind_some,← Layout.link_put]
    have ref := Uleb.Packet.source_cursor tail
    cases done : run Uleb.Packet.body (Uleb.Packet.inputFrame tail) with
    | none =>
      rw [done,Option.map_none] at ref
      cases dec : ReleaseBatch.u32 tail with
      | none => rfl
      | some x => simp [dec] at ref
    | some out =>
      rw [done,Option.map_some] at ref
      cases dec : ReleaseBatch.u32 tail with
      | none => simp [dec] at ref
      | some x =>
        simp only [dec,Option.map_some,Option.some.injEq] at ref
        have kept : r.data.get (r.packet.put f out) = r.data.get f := by
          funext i
          simp [Layout.get,Layout.put,r.disjoint]
        change some (r.data.get (r.packet.put f out),Uleb.Packet.output (r.packet.get (r.packet.put f out))) = _
        rw [kept, Layout.get_put, ref]; rfl
  · rw [if_neg fits]
    have gone : tail = [] := List.drop_eq_nil_of_le (by change bs.toList.length ≤ pos; simp; omega)
    simp [gone, ReleaseBatch.u32,ReleaseBatch.readDigits]

end RegScript.NanoBase.DirectoryCursor
