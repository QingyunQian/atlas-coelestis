import Conjectures.CatalysisHopfERK.ERK.Elimination
import Conjectures.CatalysisHopfERK.ERK.Quadratic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics
noncomputable section

theorem ode_of_kineticRelations {k : Rates (Fin 18)} {x : State} (hk : Admissible k)
    (h : KineticRelations (effective k) x) : paperODE k x = 0 := by
  have pos (i : Fin 18) (hi : i ≠ 4 := by decide) := hk.other_pos i hi
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := h
  dsimp [effective] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  field_simp [(pos 3).ne',(pos 9).ne',(pos 14).ne',(pos 17).ne',
    (add_pos (pos 7) (pos 8)).ne',(add_pos (pos 16) (pos 17)).ne',
    (add_pos (pos 12) (pos 14)).ne',(add_pos (pos 1) (pos 2)).ne'] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  funext i
  fin_cases i <;> dsimp [paperODE] <;> linarith only [e1,e2,e3,e4,e5,e6,e7,e8,e9]

namespace Parameters
variable {a : Parameters}

theorem lift_relations (ha : a.Valid) {u z : ℝ} (hu : 0 < u) (hz : 0 < z) (y : ℝ) :
    KineticRelations a (a.lift u z y) := by
  have d6 : 0 < 1+a.a8*u/a.a13 := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (mul_nonneg ha.h8 hu.le) ha.h13.le)
  have d8 := add_pos (div_pos ha.h6 ha.h11) hu
  have e6 : a.r6 u*(1+a.a8*u/a.a13) = a.a1*a.a9 := div_mul_cancel₀ _ d6.ne'
  have e8 : a.r8 u*(a.a6/a.a11+u) = a.a7*u := div_mul_cancel₀ _ d8.ne'
  have e4 : a.r4 u*a.a3 = 1+a.a2*a.r8 u := div_mul_cancel₀ _ ha.h3.ne'
  have e11 : a.r11 u*a.a5 = a.a1+a.a4*a.r6 u := div_mul_cancel₀ _ ha.h5.ne'
  field_simp [ha.h13.ne'] at e6
  field_simp [ha.h11.ne'] at e8
  constructor <;> dsimp [lift] <;> field_simp [hu.ne',hz.ne',ha.h10.ne',ha.h11.ne',
    ha.h12.ne',ha.h13.ne'] <;> first
    | linear_combination y*e4
    | linear_combination y*e11
    | linear_combination -y*e6
    | linear_combination -y*e8

theorem lift_pos (ha : a.Valid) {u z y : ℝ} (hu : 0 < u) (hz : 0 < z) (hy : 0 < y) :
    IsPos (a.lift u z y) := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  intro i
  fin_cases i <;> dsimp [lift,r4,r11,r6,r8] <;> positivity

/-- Fraction of phosphatase bound, evaluated using the rationalized smaller quadratic root. -/
def fraction (a : Parameters) (s c u : ℝ) :=
  Quadratic.smallRoot (s*a.B u) (c*(a.A u+a.B u)) (a.H u)

def freeP (a : Parameters) (s c u : ℝ) := c*(1-a.fraction s c u)
def boundP (a : Parameters) (s c u : ℝ) := c*a.fraction s c u/a.B u
def curve (a : Parameters) (s c u : ℝ) := a.lift u (a.freeP s c u) (a.boundP s c u)
def kinaseCurve (a : Parameters) (s c u : ℝ) := totalKinase (a.curve s c u)

private theorem fraction_spec (ha : a.Valid) {s c u : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : 0 < u) :
    0 < a.fraction s c u ∧ a.fraction s c u < 1 ∧
    c*(a.A u+a.B u)*(a.fraction s c u)^2 -
      (s*a.B u+c*(a.A u+a.B u)+a.H u)*a.fraction s c u + s*a.B u=0 := by
  obtain ⟨hA,hB,hH⟩ := positive_factors ha hu
  have hk := mul_pos hs hB
  have hj := mul_pos hc (add_pos hA hB)
  have h := Quadratic.smallRoot_spec hk.le hj.le hH
  have hp : 0 < a.fraction s c u := div_pos (mul_pos (by norm_num) hk)
    (add_pos_of_pos_of_nonneg (add_pos (add_pos hk hj) hH) (Real.sqrt_nonneg _))
  refine ⟨hp,h.2.1,?_⟩
  have he := h.2.2.1
  change -(c*(a.A u+a.B u))*(a.fraction s c u)^2 +
    (s*a.B u+c*(a.A u+a.B u)+a.H u)*a.fraction s c u - s*a.B u = 0 at he
  linear_combination -he

theorem curve_spec (ha : a.Valid) {s c u : ℝ} (hs : 0 < s) (hc : 0 < c) (hu : 0 < u) :
    0 < a.freeP s c u ∧ 0 < a.boundP s c u ∧
    totals (a.curve s c u) = (s,a.kinaseCurve s c u,c) := by
  obtain ⟨_,hB,_⟩ := positive_factors ha hu
  obtain ⟨ht,h1,hq⟩ := fraction_spec ha hs hc hu
  have hz : 0 < a.freeP s c u := mul_pos hc (sub_pos.mpr h1)
  have hy : 0 < a.boundP s c u := div_pos (mul_pos hc ht) hB
  refine ⟨hz,hy,Prod.ext ?_ (Prod.ext rfl ?_)⟩
  · change totalSubstrate (a.lift u _ _) = s
    have h := congrArg Prod.fst (totals_lift ha hu hz (a.boundP s c u))
    change totalSubstrate _ = _ at h
    rw [h]
    dsimp only [boundP,freeP]
    field_simp [hB.ne',hc.ne',(sub_pos.mpr h1).ne']
    linear_combination -hq
  · dsimp [curve,lift,totalPhosphatase,totals,boundP,freeP]
    field_simp [hB.ne']
    unfold B
    ring

end Parameters
end
end CatalysisHopfERK.ERK
