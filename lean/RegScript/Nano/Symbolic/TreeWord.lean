import RegScript.Nano.Symbolic.Tree

namespace RegScript.NanoBase.WordSchedule.Tree
open Std.Tactic.BVDecide

abbrev wordNode (x : BVExpr w) := Node.word ⟨w,x⟩

private theorem lookup {ns : Array Node} {i : Nat} {x : BVExpr w}
    (h : ns[i]? = some (wordNode x)) : getWord ns i = some ⟨w,x⟩ := by
  simp [getWord, h, wordNode]

private theorem width (x : BVExpr w) : Word.atWidth ⟨w,x⟩ w = some x := by
  simp [Word.atWidth]

set_option maxHeartbeats 2000000 in
def word : (x : BVExpr w) → Code (wordNode x)
  | .var i => atom ⟨w,"input",i,0,false⟩ (by intro ns; rfl)
  | .const v => atom ⟨w,"const",v.toNat,0,false⟩ (by
      intro ns
      change some (wordNode (.const (BitVec.ofNat w v.toNat))) = _
      simp)
  | .extract i n x => unary (fun _ => word x) (fun a => ⟨n,"extract",a,i,false⟩) (by
      intro ns a h; simp [decodeRow, wordRow, lookup h, wordNode])
  | .replicate n x h => unary (fun _ => word x) (fun a => ⟨w,"repeat",a,n,false⟩) (by
      intro ns a ha; subst w; simp [decodeRow, wordRow, lookup ha, wordNode])
  | .append x y h => binary (fun _ => word x) (fun _ => word y)
      (fun a b => ⟨w,"concat",a,b,false⟩) (by
      intro ns a b ha hb; subst w; simp [decodeRow, wordRow, lookup ha, lookup hb, wordNode])
  | .bin x op y =>
    let name := match op with
      | .and => "and" | .or => "or" | .xor => "xor" | .add => "add"
      | .mul => "mul" | .udiv => "udiv" | .umod => "umod"
    binary (fun _ => word x) (fun _ => word y) (fun a b => ⟨w,name,a,b,false⟩) (by
      intro ns a b ha hb
      cases op <;> simp [name, decodeRow, wordRow, lookup ha, lookup hb, width, wordNode])
  | .un op x =>
    let tag := match op with
      | .not => ("not",0) | .arithShiftRightConst n => ("asr",n)
      | .rotateLeft n => ("rol",n) | .rotateRight n => ("ror",n)
      | .reverse => ("reverse",0) | .clz => ("clz",0) | .cpop => ("cpop",0)
    unary (fun _ => word x) (fun a => ⟨w,tag.1,a,tag.2,false⟩) (by
      intro ns a ha
      cases op <;> simp [tag, decodeRow, wordRow, lookup ha, width, wordNode])
  | .shiftLeft x y => binary (fun _ => word x) (fun _ => word y)
      (fun a b => ⟨w,"shl",a,b,false⟩) (by
      intro ns a b ha hb; simp [decodeRow, wordRow, lookup ha, lookup hb, width, wordNode])
  | .shiftRight x y => binary (fun _ => word x) (fun _ => word y)
      (fun a b => ⟨w,"shr",a,b,false⟩) (by
      intro ns a b ha hb; simp [decodeRow, wordRow, lookup ha, lookup hb, width, wordNode])
  | .arithShiftRight x y => binary (fun _ => word x) (fun _ => word y)
      (fun a b => ⟨w,"ashr",a,b,false⟩) (by
      intro ns a b ha hb; simp [decodeRow, wordRow, lookup ha, lookup hb, width, wordNode])

end RegScript.NanoBase.WordSchedule.Tree
