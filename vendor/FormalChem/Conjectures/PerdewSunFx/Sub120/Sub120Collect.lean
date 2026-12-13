import Conjectures.PerdewSunFx.Sub120.Sub120Sectors
import Lean.Elab.Term

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120

abbrev Ends := Terms (Nat × Nat)
def endKey (k : Nat × Nat) := 128*k.1+k.2

inductive Buckets where
  | leaf (k : Nat × Nat) (w : Int)
  | node (cut : Nat) (l r : Buckets)

def Buckets.terms : Buckets → Ends
  | .leaf k w => if w=0 then [] else [(k,w)]
  | .node _ l r => l.terms ++ r.terms

def Buckets.ok (es : Ends) : Buckets → Bool
  | .leaf k w => es.all (fun z => z.1==k) && (es.map Prod.snd).sum==w
  | .node cut l r => l.ok (es.filter fun z => endKey z.1 < cut) &&
                       r.ok (es.filter fun z => !(endKey z.1 < cut))

theorem Buckets.sound (t : Buckets) (es : Ends) (ok : t.ok es = true) (f : Nat × Nat → ℝ) :
    value f es = value f t.terms := by
  induction t generalizing es with
  | leaf k w =>
    simp only [Buckets.ok,Bool.and_eq_true,beq_iff_eq] at ok
    have h (xs : Ends) (all : xs.all (fun z => z.1==k) = true) :
        value f xs = ((xs.map Prod.snd).sum:ℤ)*f k := by
      induction xs with
      | nil => simp [value]
      | cons z zs ih =>
        simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at all
        change (z.2:ℝ)*f z.1+value f zs = _
        rw [all.1,ih all.2]; simp [add_mul]
    rw [h es ok.1,ok.2]
    by_cases e : w=0 <;> simp [terms,e,value]
  | node cut l r il ir =>
    simp only [Buckets.ok,Bool.and_eq_true] at ok
    have H (xs : Ends) :
        value f xs = value f (xs.filter fun z => endKey z.1 < cut) +
          value f (xs.filter fun z => !(endKey z.1 < cut)) := by
      induction xs with
      | nil => simp [value]
      | cons z zs ih =>
        by_cases e : endKey z.1 < cut <;> simp [value,e,add_assoc,add_left_comm] at ih ⊢ <;> linarith only [ih]
    rw [H es,il _ ok.1,ir _ ok.2]
    simp [terms,value]

open Lean Elab Term
elab "sub120Buckets%" s:str : term => do
  let .ok j := Json.parse s.getString | throwError "invalid bucket data"
  let .ok rows := fromJson? (α := Array (Array Int)) j | throwError "invalid bucket entries"
  let mut t : Array Expr := #[]
  for z in rows do
    let e := if z[0]! == 0 then mkApp2 (Lean.mkConst ``Buckets.leaf)
      (toExpr (z[1]!.toNat,z[2]!.toNat)) (toExpr z[3]!) else
      mkApp3 (Lean.mkConst ``Buckets.node) (toExpr z[1]!.toNat) t[z[2]!.toNat]! t[z[3]!.toNat]!
    t := t.push e
  return t.back!

end PerdewSunFx.Sub120
