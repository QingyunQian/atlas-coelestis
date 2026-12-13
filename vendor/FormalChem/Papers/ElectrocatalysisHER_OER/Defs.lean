import ChemPaperLib.Electrochemistry.ButlerVolmer
import ChemPaperLib.SurfaceAndCatalysis.Simplex
import ChemPaperLib.Thermodynamics.OpenThermodynamics
import ChemPaperLib.Dynamics.Flow
import Mathlib.Data.Fin.VecNotation

namespace Papers.ElectrocatalysisHER_OER

open ChemPaperLib.Dynamics ChemPaperLib.SurfaceAndCatalysis ChemPaperLib.Electrochemistry ChemPaperLib.Thermodynamics

open Set
open scoped BigOperators
noncomputable section

structure VHTRates where
  kV : ℝ
  kmV : ℝ
  kH : ℝ
  kmH : ℝ
  kT : ℝ
  kmT : ℝ

def VHTRates.Pos (r : VHTRates) : Prop :=
  0 < r.kV ∧ 0 < r.kmV ∧ 0 < r.kH ∧ 0 < r.kmH ∧ 0 < r.kT ∧ 0 < r.kmT

def VHTRates.Inward (r : VHTRates) : Prop :=
  0 ≤ r.kV + r.kmH ∧ 0 ≤ r.kmV + r.kH ∧ 0 ≤ r.kT ∧ 0 ≤ r.kmT ∧
  0 < (r.kV + r.kmH) + 2 * r.kmT ∧ 0 < (r.kmV + r.kH) + 2 * r.kT

/-- Species order: vacancy, adsorbed H. Reaction order: Volmer, Heyrovsky, Tafel. -/
def vhtForward (r : VHTRates) (θ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![r.kV * θ 0, r.kH * θ 1, r.kT * (θ 1)^2]

def vhtReverse (r : VHTRates) (θ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![r.kmV * θ 1, r.kmH * θ 0, r.kmT * (θ 0)^2]

def vhtFlux (r : VHTRates) (θ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  vhtForward r θ - vhtReverse r θ

def vhtVF2D (r : VHTRates) (θ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let J := vhtFlux r θ
  ![-J 0 + J 1 + 2 * J 2, J 0 - J 1 - 2 * J 2]

def vhtLift (h : ℝ) : Fin 2 → ℝ := ![1 - h, h]

def vhtRHS1D (r : VHTRates) (h : ℝ) : ℝ :=
  (r.kV + r.kmH) * (1 - h) - (r.kmV + r.kH) * h +
    2 * r.kmT * (1 - h)^2 - 2 * r.kT * h^2

def vhtForwardSolution (r : VHTRates) (h₀ : ℝ) (h : ℝ → ℝ) : Prop :=
  h 0 = h₀ ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt h (vhtRHS1D r (h t)) (Ici 0) t

def vhtDecayRate (r : VHTRates) : ℝ :=
  (r.kV + r.kmH) + (r.kmV + r.kH) + 4 * min r.kT r.kmT

/-- The interior steady state, obtained from the quadratic in the odds h/(1-h). -/
def vhtSteady (r : VHTRates) : ℝ :=
  let A := r.kV + r.kmH
  let B := r.kmV + r.kH
  let C := A + 2 * r.kmT
  let D := B + 2 * r.kT
  2 * C / (2 * C + (B - A) + Real.sqrt ((B - A)^2 + 4 * C * D))

structure VHTBVParams where
  kV0 : ℝ
  kmV0 : ℝ
  kH0 : ℝ
  kmH0 : ℝ
  kT : ℝ
  kmT : ℝ
  αV : ℝ
  αH : ℝ
  /-- Positive potential scale F/(RT). -/
  f : ℝ
  kV0_pos : 0 < kV0
  kmV0_pos : 0 < kmV0
  kH0_pos : 0 < kH0
  kmH0_pos : 0 < kmH0
  kT_pos : 0 < kT
  kmT_pos : 0 < kmT
  αV_mem : αV ∈ Icc (0 : ℝ) 1
  αH_mem : αH ∈ Icc (0 : ℝ) 1
  f_pos : 0 < f

/-- The independent variable is dimensionless cathodic drive u = -f η. -/
def VHTBVParams.ratesAtDrive (p : VHTBVParams) (u : ℝ) : VHTRates where
  kV := bvForward p.kV0 p.αV 1 u
  kmV := bvReverse p.kmV0 p.αV 1 u
  kH := bvForward p.kH0 p.αH 1 u
  kmH := bvReverse p.kmH0 p.αH 1 u
  kT := p.kT
  kmT := p.kmT

theorem VHTBVParams.ratesAtDrive_pos (p : VHTBVParams) (u : ℝ) :
    (p.ratesAtDrive u).Pos :=
  ⟨bvForward_pos p.kV0_pos _ _ _, bvReverse_pos p.kmV0_pos _ _ _,
   bvForward_pos p.kH0_pos _ _ _, bvReverse_pos p.kmH0_pos _ _ _, p.kT_pos, p.kmT_pos⟩

theorem VHTRates.Pos.inward {r : VHTRates} (hr : r.Pos) : r.Inward := by
  rcases hr with ⟨hV, hmV, hH, hmH, hT, hmT⟩
  unfold VHTRates.Inward
  exact ⟨by positivity, by positivity, hT.le, hmT.le, by positivity, by positivity⟩

def VHTBVParams.ThermodynamicallyConsistent (p : VHTBVParams) : Prop :=
  let KV := p.kV0 / p.kmV0
  let KH := p.kH0 / p.kmH0
  let KT := p.kT / p.kmT
  KV * KT = KH ∧ KV * KH = 1

def vhtKinetics (r : VHTRates) (hr : r.Pos) : PositiveKinetics (Fin 2) (Fin 3) where
  domain := Set.ofPred (OpenSimplex (Fin 2))
  forward := fun j θ => vhtForward r θ j
  reverse := fun j θ => vhtReverse r θ j
  forward_pos := by
    rintro θ hθ j
    rcases hr with ⟨hV, _, hH, _, hT, _⟩
    have h₀ := hθ.1 (0 : Fin 2)
    have h₁ := hθ.1 (1 : Fin 2)
    fin_cases j <;> simp [vhtForward] <;> positivity
  reverse_pos := by
    rintro θ hθ j
    rcases hr with ⟨_, hmV, _, hmH, _, hmT⟩
    have h₀ := hθ.1 (0 : Fin 2)
    have h₁ := hθ.1 (1 : Fin 2)
    fin_cases j <;> simp [vhtReverse] <;> positivity

def vhtDetailedBalance (r : VHTRates) (h : ℝ) : Prop :=
  ∀ j, vhtFlux r (vhtLift h) j = 0

/-- Reduction-positive current in units of the single-electron Faraday factor. -/
def vhtCurrent (r : VHTRates) (h : ℝ) : ℝ :=
  let J := vhtFlux r (vhtLift h)
  J 0 + J 1

def vhtSteadyCurrent (p : VHTBVParams) (u : ℝ) : ℝ :=
  let r := p.ratesAtDrive u
  vhtCurrent r (vhtSteady r)

/-- Edge i leads from i to i+1, in the order *, *OH, *O, *OOH. -/
def oerEdgeFlux (u v θ : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  u i * θ i - v i * θ (i + 1)

def oerVF (u v θ : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  oerEdgeFlux u v θ (i - 1) - oerEdgeFlux u v θ i

/-- The four terms delete edges i, i+1, i+2, i+3 respectively and orient toward i. -/
def oerTreeWeight (u v : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  u (i + 1) * u (i + 2) * u (i + 3) +
  v i * u (i + 2) * u (i + 3) +
  v i * v (i + 1) * u (i + 3) +
  v i * v (i + 1) * v (i + 2)

def oerDenom (u v : Fin 4 → ℝ) : ℝ := ∑ i, oerTreeWeight u v i

def oerSteady (u v : Fin 4 → ℝ) (i : Fin 4) : ℝ := oerTreeWeight u v i / oerDenom u v

def oerNetFlux (u v : Fin 4 → ℝ) : ℝ := ((∏ i, u i) - ∏ i, v i) / oerDenom u v

def oerChiSq (π θ : Fin 4 → ℝ) : ℝ := ∑ i, (θ i - π i)^2 / π i

def oerL1 (π θ : Fin 4 → ℝ) : ℝ := ∑ i, |θ i - π i|

/-- Each pair of vertices can be joined by at most three edges. Cauchy–Schwarz
bounds the squared density difference by the sum of inverse edge conductances
times the Dirichlet dissipation. -/
def oerDecayRate (u v : Fin 4 → ℝ) : ℝ :=
  let π := oerSteady u v
  (∑ i, (u i * π i + v i * π (i + 1))⁻¹)⁻¹

structure OERBVParams where
  a : Fin 4 → ℝ
  b : Fin 4 → ℝ
  α : Fin 4 → ℝ
  f : ℝ
  a_pos : ∀ i, 0 < a i
  b_pos : ∀ i, 0 < b i
  f_pos : 0 < f

def oerNetFluxBV (p : OERBVParams) (η : ℝ) : ℝ :=
  oerNetFlux (fun i => bvForward (p.a i) (p.α i) p.f η)
    (fun i => bvReverse (p.b i) (p.α i) p.f η)

end
end Papers.ElectrocatalysisHER_OER
