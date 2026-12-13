import Conjectures.PerdewSunFx.Sub120.Sub120Cover
import Lean.Elab.Term

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120
open Lean Elab Term

private def parse {α : Type} [FromJson α] (s : TSyntax `str) : TermElabM α := do
  let .ok j := Json.parse s.getString | throwError "invalid JSON literal"
  let .ok a := fromJson? j | throwError "invalid certificate data"
  return a

elab "sub120Axis%" s:str : term => do
  let rows ← parse (α := Array (Array Int)) s
  let mut t := #[Lean.mkConst ``Axis.nil]
  for v in rows do
    let typ := Lean.mkConst ``Row
    let o := if v.size == 2 then mkApp (Lean.mkConst ``Option.none [.zero]) typ
      else mkApp2 (Lean.mkConst ``Option.some [.zero]) typ
        (mkApp4 (Lean.mkConst ``Row.mk) (toExpr v[2]!.toNat) (toExpr v[3]!.toNat) (toExpr v[4]!) (toExpr v[5]!))
    t := t.push (mkApp3 (Lean.mkConst ``Axis.node) o t[v[0]!.toNat]! t[v[1]!.toNat]!)
  return t.back!

elab "sub120Channels%" s:str : term => do
  let cs ← parse (α := List (Nat × List (Nat × (Nat × Int)))) s
  let ty := Lean.mkConst ``Channel
  return cs.foldr (fun (a,bs) xs => mkApp3 (Lean.mkConst ``List.cons [.zero]) ty
    (mkApp2 (Lean.mkConst ``Channel.mk) (toExpr a) (toExpr bs)) xs) (mkApp (Lean.mkConst ``List.nil [.zero]) ty)

elab "sub120Ends%" s:str : term => do
  return toExpr (← parse (α := List ((Nat × Nat) × Int)) s)

elab "sub120Sector%" s:str : term => do
  let (cuts,(l,r)) ← parse (α := Array Nat × (List (Nat × Int) × List (Nat × Int))) s
  return mkAppN (Lean.mkConst ``Sector.mk) #[toExpr cuts[0]!,toExpr cuts[1]!,toExpr cuts[2]!,toExpr cuts[3]!,toExpr l,toExpr r]

elab "sub120Knots%" s:str : term => do
  let rows ← parse (α := Array (Array Nat)) s
  let mut nodes := #[Lean.mkConst ``Knots.tip]
  for z in rows do
    nodes := nodes.push (mkApp4 (Lean.mkConst ``Knots.cut) (toExpr z[0]!) (toExpr z[1]!) nodes[z[2]!]! nodes[z[3]!]!)
  return nodes.back!

elab "sub120Tile%" s:str : term => do
  let mut t : Array Expr := #[]
  let rules := #[``RayMethod.nonpos,``RayMethod.am,``RayMethod.sectorHi,``RayMethod.cellHi,
    ``RayMethod.sectorLo,``RayMethod.cellLo]
  let mut needed := 0
  let mut args : Array Expr := #[]
  for c in s.getString.toList do
    if needed > 0 then
      let n := c.toNat-'a'.toNat
      unless 'a' ≤ c && n < rules.size do throwError "invalid ray method"
      args := args.push (Lean.mkConst rules[n]!)
      if args.size == needed then
        t := t.push (mkAppN (Lean.mkConst (if needed==1 then ``Tile.single else ``Tile.ray)) args)
        needed := 0
        args := #[]
      continue
    match c with
    | 'X' => t := t.push (Lean.mkConst ``Tile.skip)
    | 'T' => t := t.push (Lean.mkConst ``Tile.tail)
    | 'W' => needed := 1
    | 'V' => needed := 4
    | '3' | '4' =>
      let n := if c=='3' then 3 else 4
      let children := t.extract (t.size-n) t.size
      t := (t.extract 0 (t.size-n)).push (mkAppN (Lean.mkConst (if c=='3' then ``Tile.diag else ``Tile.full)) children)
    | _ => throwError "invalid tile constructor"
  unless t.size == 1 && needed == 0 do throwError "incomplete tile"
  return t.back!

end PerdewSunFx.Sub120
