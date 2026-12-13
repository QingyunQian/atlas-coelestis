import Conjectures.PerdewSunFx.Sub120.Sub120Taylor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
namespace PerdewSunFx.Sub120
open Certificate PerdewSunReflect
noncomputable section

def alternating : List ℤ → Bool
  | [] => true
  | [a] => 0 ≤ a
  | a :: b :: xs => 0 ≤ a && b ≤ 0 && alternating xs

private theorem even_cons (a : ℤ) (cs : List ℤ) :
    evenCoeffs (a::cs) = a.natAbs :: evenCoeffs cs.tail := by cases cs <;> rfl

private theorem split_horner (s : ℕ) (cs : List ℤ) (h : alternating cs = true) :
    horner s cs = (natHorner (s*s) (evenCoeffs cs) : ℤ) -
      (s : ℤ) * natHorner (s*s) (evenCoeffs cs.tail) := by
  induction cs using alternating.induct with
  | case1 => simp [horner, evenCoeffs, natHorner]
  | case2 a =>
    have ha : 0 ≤ a := by simpa [alternating] using h
    simp [horner,evenCoeffs,natHorner,abs_of_nonneg ha]
  | case3 a b cs ih =>
    simp only [alternating, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [horner,horner,ih h.2]
    simp only [List.tail_cons,even_cons,natHorner,Nat.cast_add,Nat.cast_mul,
      Int.natCast_natAbs,abs_of_nonneg h.1.1,abs_of_nonpos h.1.2]
    ring

private theorem horner_mono (cs : List ℕ) {x y : ℕ} (h : x ≤ y) :
    natHorner x cs ≤ natHorner y cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => exact Nat.add_le_add_left (Nat.mul_le_mul h ih) a

private theorem horner_mod (cs : List ℕ) {x b z : ℕ} (hx : x ≤ z)
    (hz : natHorner z cs < b-z) :
    natHorner b cs % (b-x) = natHorner x cs := by
  have xb : x ≤ b := by omega
  have he : Nat.ModEq (b-x) b x := by
    change b % (b-x) = x % (b-x)
    calc
      _ = ((b-x)+x) % (b-x) := by rw [Nat.sub_add_cancel xb]
      _ = _ := by simp
  have congruent (ds : List ℕ) : Nat.ModEq (b-x) (natHorner b ds) (natHorner x ds) := by
    induction ds with
    | nil => rfl
    | cons a ds ih => exact (he.mul ih).add_left a
  calc
    natHorner b cs % (b-x) = natHorner x cs % (b-x) := congruent cs
    _ = natHorner x cs := Nat.mod_eq_of_lt ((horner_mono cs hx).trans_lt
      (hz.trans_le (Nat.sub_le_sub_left hx b)))


structure Packing where
  limit : Nat
  base : Nat
  even : Nat
  odd : Nat

structure Packing.Valid (p : Packing) (t : Taylor) : Prop where
  alt : alternating t.cs = true
  neg : -((t.last.natAbs:ℕ):ℤ) = t.last
  ev : p.even = natHorner p.base (evenCoeffs t.cs)
  od : p.odd = natHorner p.base (evenCoeffs t.cs.tail)
  evBound : natHorner (p.limit^4) (evenCoeffs t.cs) < p.base-p.limit^4
  odBound : natHorner (p.limit^4) (evenCoeffs t.cs.tail) < p.base-p.limit^4

def Packing.ok (p : Packing) (t : Taylor) (k : Nat) (v : IV) : Bool :=
  let s := k*k
  let m := p.base-s*s
  let hi : Int := (k*(p.even%m):Nat) - ((k*s*(p.odd%m):Nat):Int)
  let lo := hi - ((t.last.natAbs*k^(2*(2*t.n+1)+1):Nat):Int)
  k ≤ p.limit && v.1*(t.den:ℤ) ≤ lo*1000000000 && hi*1000000000 ≤ v.2*(t.den:ℤ)

theorem Packing.sound {p : Packing} {t : Taylor} (valid : p.Valid t) (tv : t.Valid)
    {k : Nat} {v : IV} (ok : p.ok t k v = true) :
    (v.1:ℝ)/1000000000 ≤ sincPrim 1 (k/131072) ∧ sincPrim 1 (k/131072) ≤ (v.2:ℝ)/1000000000 := by
  apply Taylor.sound tv
  simp only [Packing.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  have z : k*k*(k*k) ≤ p.limit^4 := by rw [show k*k*(k*k)=k^4 by ring]; gcongr; exact ok.1.1
  have E := horner_mod (evenCoeffs t.cs) z valid.evBound
  have O := horner_mod (evenCoeffs t.cs.tail) z valid.odBound
  rw [← valid.ev] at E
  rw [← valid.od] at O
  have eq : ((k*(p.even%(p.base-k*k*(k*k))):Nat):ℤ) -
      ((k*(k*k)*(p.odd%(p.base-k*k*(k*k))):Nat):ℤ) = (k:ℤ)*horner ((k:ℤ)*k) t.cs := by
    rw [E,O,← Nat.cast_mul (α := ℤ),split_horner _ _ valid.alt]
    push_cast
    ring
  simp only [eq] at ok
  simpa only [Taylor.ok,Bool.and_eq_true,decide_eq_true_eq,Nat.cast_mul,Nat.cast_pow,
    sub_eq_add_neg,← neg_mul,valid.neg] using And.intro ok.1.2 ok.2

end

open Lean Elab Term
private def makeCoeffs (n : Nat) : Nat × List Int := Id.run do
  let ds := (List.range (n+2)).map fun j => (2*j).factorial*(2*j+1)^2*131072^(2*j+1)
  let den := ds.foldl Nat.lcm 1
  return (den,ds.zipIdx.map fun (d,j) => if j%2=0 then (den/d:Nat) else -((den/d:Nat):Int))

elab "sub120Taylor%" n:num : term => do
  let deg := n.getNat
  let (den,c) := makeCoeffs deg
  return mkApp4 (Lean.mkConst ``Taylor.mk) (toExpr (deg/2)) (toExpr den) (toExpr c.dropLast) (toExpr c.getLast!)

elab "sub120Packing%" n:num limit:num : term => do
  let (_,all) := makeCoeffs n.getNat
  let c := all.dropLast
  let ev := (c.zipIdx.filter fun (_,j) => j%2==0).map fun (v,_) => v.natAbs
  let od := (c.zipIdx.filter fun (_,j) => j%2==1).map fun (v,_) => v.natAbs
  let eval := fun (x : Nat) (xs : List Nat) => xs.foldr (fun a v => a+x*v) 0
  let z := limit.getNat^4
  let base := 2^((max (eval z ev) (eval z od)+z).log2+1)
  return mkApp4 (Lean.mkConst ``Packing.mk) (toExpr limit.getNat) (toExpr base) (toExpr (eval base ev)) (toExpr (eval base od))

end PerdewSunFx.Sub120
