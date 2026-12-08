import RegScript.Wire

namespace RegScript.Wire

/-- Scan classification for all byte strings of length at most two.
0 means malformed, 1 means a decoded program, and 2 means success marker. -/
@[export regscript_short_scan]
def shortScan (len header kind : UInt8) : UInt8 := Id.run do
  if len == 0 then return 1
  let op := header / 16
  if op == 2 || op == 8 || op == 15 || (op == 5 && header != 0x50) || header == 0xcf then
    return 2
  if len == 1 then return 0
  if op == 0 || op == 13 || (op == 6 && kind == 0) || (op == 12 && kind != 0xff) then return 1
  if op != 11 then return 0
  if kind == 0x10 || kind == 0x21 || kind == 0x22 || kind >= 0x2a then return 2
  if header != 0xb0 && ((0x11 ≤ kind && kind ≤ 0x14) || kind == 0x19 ||
      (0x1b ≤ kind && kind ≤ 0x1f) || kind == 0x23) then return 2
  if kind == 0x01 || kind == 0x16 || kind == 0x1a then return 1
  return 0

def ScanResult.tag : ScanResult → UInt8
  | .malformed => 0
  | .program _ => 1
  | .success => 2

theorem short_empty (h k : UInt8) : shortScan 0 h k = (scan []).tag := rfl

set_option maxRecDepth 4000 in
theorem short_one (header kind : UInt8) :
    shortScan 1 header kind = (scan [header]).tag := by
  have all : ∀ h : Fin 256, shortScan 1 h.val.toUInt8 0 = (scan [h.val.toUInt8]).tag := by decide
  have := all ⟨header.toNat, header.toNat_lt⟩
  rw [show shortScan 1 header kind = shortScan 1 header 0 by simp [shortScan]]
  simpa only [Nat.toUInt8, UInt8.ofNat_toNat] using this

private theorem row (h k : UInt8) (verify : ∀ i : Fin 256,
    shortScan 2 h i.val.toUInt8 = (scan [h,i.val.toUInt8]).tag) :
    shortScan 2 h k = (scan [h,k]).tag := by
  simpa only [Nat.toUInt8, UInt8.ofNat_toNat] using verify ⟨k.toNat,k.toNat_lt⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem short_two (header kind : UInt8) :
    shortScan 2 header kind = (scan [header,kind]).tag := by
  have all : ∀ h : Fin 256, shortScan 2 h.val.toUInt8 kind = (scan [h.val.toUInt8,kind]).tag := by
    repeat' refine Fin.forall_fin_succ.mpr ⟨?_, ?_⟩
    all_goals first | rfl | exact fun i => i.elim0 | apply row; decide
  simpa only [Nat.toUInt8, UInt8.ofNat_toNat] using all ⟨header.toNat,header.toNat_lt⟩

end RegScript.Wire
