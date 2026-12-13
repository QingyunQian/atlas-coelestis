import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flory–Huggins mixing free energy

In the incompressible binary lattice model, a solvent molecule occupies one site,
a polymer chain occupies `N` sites, and `φ` is the polymer volume fraction.
Derivatives in `φ` hold the interaction parameter `χ` fixed.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.FloryHuggins

open Set
open scoped Topology

noncomputable section

/-- Mixing free energy per lattice site in units of `k_B T`. -/
def mixingFreeEnergy (N χ φ : ℝ) : ℝ :=
  (φ / N) * Real.log φ + (1 - φ) * Real.log (1 - φ) + χ * φ * (1 - φ)

def mixingFreeEnergyDeriv1 (N χ φ : ℝ) : ℝ :=
  (Real.log φ + 1) / N - (Real.log (1 - φ) + 1) + χ * (1 - 2 * φ)

def mixingFreeEnergyDeriv2 (N χ φ : ℝ) : ℝ :=
  1 / (N * φ) + 1 / (1 - φ) - 2 * χ

def mixingFreeEnergyDeriv3 (N φ : ℝ) : ℝ :=
  -1 / (N * φ ^ 2) + 1 / (1 - φ) ^ 2

abbrev fhFreeEnergy := mixingFreeEnergy
abbrev fhDeriv1 := mixingFreeEnergyDeriv1
abbrev fhDeriv2 := mixingFreeEnergyDeriv2
abbrev fhDeriv3 := mixingFreeEnergyDeriv3

/-- Interaction parameter at which the free-energy curvature vanishes. -/
def chiSpinodal (N φ : ℝ) : ℝ := (1 / 2) * (1 / (N * φ) + 1 / (1 - φ))

def phiCrit (N : ℝ) : ℝ := 1 / (1 + Real.sqrt N)

def chiCrit (N : ℝ) : ℝ := (1 / 2) * (1 + 1 / Real.sqrt N) ^ 2

variable {N χ φ : ℝ}

theorem hasDerivAt_fhFreeEnergy (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    HasDerivAt (fhFreeEnergy N χ) (fhDeriv1 N χ φ) φ := by
  have hx := hasDerivAt_id φ
  have hs := hx.const_sub 1
  have hsol := sub_pos.mpr hφ.2
  apply ((((hx.div_const N).mul (hx.log hφ.1.ne')).add (hs.mul (hs.log hsol.ne'))).add
    ((hx.const_mul χ).mul hs)).congr_deriv
  dsimp [fhDeriv1, mixingFreeEnergyDeriv1]
  field_simp [hN.ne', hφ.1.ne', hsol.ne']
  ring

theorem hasDerivAt_fhDeriv1 (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    HasDerivAt (fhDeriv1 N χ) (fhDeriv2 N χ φ) φ := by
  have hx := hasDerivAt_id φ
  have hs := hx.const_sub 1
  have hsol := sub_pos.mpr hφ.2
  apply (((((hx.log hφ.1.ne').add_const 1).div_const N).sub
    ((hs.log hsol.ne').add_const 1)).add (((hx.const_mul 2).const_sub 1).const_mul χ)).congr_deriv
  dsimp [fhDeriv2, mixingFreeEnergyDeriv2]
  field_simp [hN.ne', hφ.1.ne', hsol.ne']
  ring

theorem hasDerivAt_fhDeriv2 (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    HasDerivAt (fhDeriv2 N χ) (fhDeriv3 N φ) φ := by
  have hx := hasDerivAt_id φ
  have hone := hasDerivAt_const φ (1 : ℝ)
  have hsol := sub_pos.mpr hφ.2
  apply (((hone.fun_div (hx.const_mul N) (mul_pos hN hφ.1).ne').add
    (hone.fun_div (hx.const_sub 1) hsol.ne')).sub_const (2 * χ)).congr_deriv
  dsimp [fhDeriv3, mixingFreeEnergyDeriv3]
  field_simp [hN.ne', hφ.1.ne', hsol.ne']
  ring

theorem fhDeriv2_nonneg_iff : 0 ≤ fhDeriv2 N χ φ ↔ χ ≤ chiSpinodal N φ := by
  unfold fhDeriv2 mixingFreeEnergyDeriv2 chiSpinodal
  constructor <;> intro h <;> linarith

theorem fhDeriv2_pos_iff : 0 < fhDeriv2 N χ φ ↔ χ < chiSpinodal N φ := by
  unfold fhDeriv2 mixingFreeEnergyDeriv2 chiSpinodal
  constructor <;> intro h <;> linarith

theorem fhDeriv2_neg_iff : fhDeriv2 N χ φ < 0 ↔ chiSpinodal N φ < χ := by
  unfold fhDeriv2 mixingFreeEnergyDeriv2 chiSpinodal
  constructor <;> intro h <;> linarith

theorem phiCrit_mem_Ioo (hN : 0 < N) : phiCrit N ∈ Ioo 0 1 := by
  have hs := Real.sqrt_pos.2 hN
  unfold phiCrit
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem chiSpinodal_sub_chiCrit (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    chiSpinodal N φ - chiCrit N =
      ((1 - φ) - Real.sqrt N * φ) ^ 2 / (2 * N * φ * (1 - φ)) := by
  unfold chiSpinodal chiCrit
  set s := Real.sqrt N
  have hs : 0 < s := Real.sqrt_pos.2 hN
  have hsq : s ^ 2 = N := Real.sq_sqrt hN.le
  rw [← hsq]
  field_simp [hs.ne', hφ.1.ne', (sub_pos.mpr hφ.2).ne']
  ring

theorem chiCrit_le_chiSpinodal (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    chiCrit N ≤ chiSpinodal N φ := by
  apply sub_nonneg.mp
  rw [chiSpinodal_sub_chiCrit hN hφ]
  exact div_nonneg (sq_nonneg _)
    (mul_pos (mul_pos (mul_pos (by norm_num) hN) hφ.1) (sub_pos.mpr hφ.2)).le

theorem chiSpinodal_eq_chiCrit_iff (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    chiSpinodal N φ = chiCrit N ↔ φ = phiCrit N := by
  have hden : 2 * N * φ * (1 - φ) ≠ 0 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hN) hφ.1) (sub_pos.mpr hφ.2)).ne'
  rw [← sub_eq_zero, chiSpinodal_sub_chiCrit hN hφ, div_eq_zero_iff, or_iff_left hden,
    sq_eq_zero_iff, phiCrit, eq_div_iff (by positivity : 1 + Real.sqrt N ≠ 0)]
  constructor <;> intro h <;> linarith only [h]

theorem fhDeriv3_phiCrit (hN : 0 < N) : fhDeriv3 N (phiCrit N) = 0 := by
  have hs := Real.sqrt_pos.2 hN
  have hcomp : 1 - phiCrit N = Real.sqrt N * phiCrit N := by
    unfold phiCrit
    field_simp
    ring
  unfold fhDeriv3 mixingFreeEnergyDeriv3
  rw [hcomp, mul_pow, Real.sq_sqrt hN.le]
  ring

@[simp] theorem phiCrit_one : phiCrit 1 = 1 / 2 := by norm_num [phiCrit]

@[simp] theorem chiCrit_one : chiCrit 1 = 2 := by norm_num [chiCrit]

private theorem hasDerivAt_deriv_fhFreeEnergy (hN : 0 < N) (hφ : φ ∈ Ioo 0 1) :
    HasDerivAt (deriv (fhFreeEnergy N χ)) (fhDeriv2 N χ φ) φ :=
  (hasDerivAt_fhDeriv1 hN hφ).congr_of_eventuallyEq <|
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hφ) fun _ hx => (hasDerivAt_fhFreeEnergy hN hx).deriv

theorem convexOn_fhFreeEnergy_of_le_chiCrit (hN : 1 ≤ N) (hχ : χ ≤ chiCrit N) :
    ConvexOn ℝ (Ioo 0 1) (fhFreeEnergy N χ) := by
  have hpos := lt_of_lt_of_le zero_lt_one hN
  apply convexOn_of_deriv2_nonneg' (convex_Ioo ..)
  · exact fun x hx => (hasDerivAt_fhFreeEnergy hpos hx).differentiableAt.differentiableWithinAt
  · exact fun x hx => (hasDerivAt_deriv_fhFreeEnergy hpos hx).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv (fhFreeEnergy N χ)) x
    rw [(hasDerivAt_deriv_fhFreeEnergy hpos hx).deriv, fhDeriv2_nonneg_iff]
    exact hχ.trans (chiCrit_le_chiSpinodal hpos hx)

theorem strictConvexOn_fhFreeEnergy_of_lt_chiCrit (hN : 1 ≤ N) (hχ : χ < chiCrit N) :
    StrictConvexOn ℝ (Ioo 0 1) (fhFreeEnergy N χ) := by
  have hpos := lt_of_lt_of_le zero_lt_one hN
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo ..)
  · exact fun x hx => (hasDerivAt_fhFreeEnergy hpos hx).continuousAt.continuousWithinAt
  · intro x hx
    change 0 < deriv (deriv (fhFreeEnergy N χ)) x
    rw [(hasDerivAt_deriv_fhFreeEnergy hpos hx).deriv, fhDeriv2_pos_iff]
    exact hχ.trans_le (chiCrit_le_chiSpinodal hpos hx)

theorem exists_spinodal_interval_of_chiCrit_lt (hN : 1 ≤ N) (hχ : chiCrit N < χ) :
    ∃ δ > 0, Ioo (phiCrit N - δ) (phiCrit N + δ) ⊆ Ioo 0 1 ∧
      ∀ φ ∈ Ioo (phiCrit N - δ) (phiCrit N + δ), fhDeriv2 N χ φ < 0 := by
  have hpos := lt_of_lt_of_le zero_lt_one hN
  have hc := phiCrit_mem_Ioo hpos
  have hneg : fhDeriv2 N χ (phiCrit N) < 0 := fhDeriv2_neg_iff.2 <| by
    rwa [(chiSpinodal_eq_chiCrit_iff hpos hc).2 rfl]
  have hnear := Filter.Eventually.and (isOpen_Ioo.mem_nhds hc)
    ((hasDerivAt_fhDeriv2 hpos hc).continuousAt.eventually_lt continuousAt_const hneg)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  rw [Real.ball_eq_Ioo] at hball
  exact ⟨δ, hδ, fun x hx => (hball hx).1, fun x hx => (hball hx).2⟩

end

end ChemPaperLib.PolymerAndSoftMatter.FloryHuggins
