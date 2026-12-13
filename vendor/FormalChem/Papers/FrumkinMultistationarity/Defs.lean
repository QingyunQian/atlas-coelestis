import ChemPaperLib.SurfaceAndCatalysis.Simplex
import ChemPaperLib.Thermodynamics.OpenThermodynamics
import ChemPaperLib.Dynamics.Flow
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Papers.FrumkinMultistationarity

open ChemPaperLib.Dynamics ChemPaperLib.SurfaceAndCatalysis

open Set Filter Matrix
open scoped BigOperators Topology Matrix

noncomputable section

def frumkinPhi {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.log (θ i / vacancy θ) + (G *ᵥ θ) i

def frumkinL1 {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ i, |v i|) + |∑ i, v i|

def FrumkinMonostableMatrix {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (G *ᵥ v) + (frumkinL1 v) ^ 2

structure FrumkinAdsorptionNetwork (n m : ℕ) where
  G : Matrix (Fin n) (Fin n) ℝ
  symmetric : G.transpose = G
  c : Fin n → ℝ
  α : Fin n → ℝ
  α_mem : ∀ i, α i ∈ Icc (0 : ℝ) 1
  kp : Fin n → Fin m → ℝ
  km : Fin n → Fin m → ℝ
  kp_pos : ∀ i r, 0 < kp i r
  km_pos : ∀ i r, 0 < km i r
  β : Fin n → Fin m → ℝ
  β_mem : ∀ i r, β i r ∈ Icc (0 : ℝ) 1
  z : Fin n → Fin m → ℝ

def frumkinForward {n m : ℕ} (net : FrumkinAdsorptionNetwork n m)
    (η : ℝ) (θ : Fin n → ℝ) (i : Fin n) (r : Fin m) : ℝ :=
  vacancy θ * net.kp i r *
    Real.exp (net.β i r * net.z i r * η - net.α i * (net.c i + (net.G *ᵥ θ) i))

def frumkinReverse {n m : ℕ} (net : FrumkinAdsorptionNetwork n m)
    (η : ℝ) (θ : Fin n → ℝ) (i : Fin n) (r : Fin m) : ℝ :=
  θ i * net.km i r *
    Real.exp (-(1 - net.β i r) * net.z i r * η +
      (1 - net.α i) * (net.c i + (net.G *ᵥ θ) i))

def frumkinVF {n m : ℕ} (net : FrumkinAdsorptionNetwork n m)
    (η : ℝ) (θ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ r, (frumkinForward net η θ i r - frumkinReverse net η θ i r)

def frumkinCurrent {n m : ℕ} (net : FrumkinAdsorptionNetwork n m)
    (η : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ r, net.z i r * (frumkinForward net η θ i r - frumkinReverse net η θ i r)

def twoIntermG (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-a, 0; 0, 0]

def twoIntermOffset : Fin 2 → ℝ := ![3, 0]

/-- Channels 0, 1, 2 are respectively R+ + e- + * ⇌ X*,
P + * ⇌ X*, and B + * ⇌ Y*. -/
def twoIntermForward (a η : ℝ) (θ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(3 / 2 : ℝ) * vacancy θ * Real.exp (η / 2 + a * θ 0 - 3),
    (1 / 2 : ℝ) * vacancy θ * Real.exp (a * θ 0 - 3), vacancy θ]

def twoIntermReverse (η : ℝ) (θ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(1 / 4 : ℝ) * θ 0 * Real.exp (-η / 2), (3 / 4 : ℝ) * θ 0, θ 1]

def twoIntermFlux (a η : ℝ) (θ : Fin 2 → ℝ) (r : Fin 3) : ℝ :=
  twoIntermForward a η θ r - twoIntermReverse η θ r

def twoIntermVF (a η : ℝ) (θ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![twoIntermFlux a η θ 0 + twoIntermFlux a η θ 1, twoIntermFlux a η θ 2]

def twoIntermCurrent (a η : ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  twoIntermFlux a η θ 0

def twoIntermAdsorptionFactor (a η : ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  ((3 / 2 : ℝ) * Real.exp (η / 2) + 1 / 2) * Real.exp (a * θ 0 - 3)

def twoIntermDesorptionFactor (η : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-η / 2) + 3 / 4

def twoIntermJac (a η : ℝ) (θ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![twoIntermAdsorptionFactor a η θ * (a * vacancy θ - 1) -
       twoIntermDesorptionFactor η, -twoIntermAdsorptionFactor a η θ;
     -1, -2]

def twoIntermCycleAffinity (a η : ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  Real.log (twoIntermForward a η θ 0 / twoIntermReverse η θ 0) -
    Real.log (twoIntermForward a η θ 1 / twoIntermReverse η θ 1)

/-- The Y channel is split into two equal positive parallel channels solely to
embed the three-channel model in the uniform Fin n × Fin m indexing. -/
def twoIntermNetwork (a : ℝ) : FrumkinAdsorptionNetwork 2 2 where
  G := twoIntermG a
  symmetric := by ext i j; fin_cases i <;> fin_cases j <;> simp [twoIntermG]
  c := twoIntermOffset
  α := fun _ => 1
  α_mem := by intro i; exact ⟨by norm_num, le_rfl⟩
  kp := ![![(3 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]]
  km := ![![(1 / 4 : ℝ), 3 / 4], ![1 / 2, 1 / 2]]
  kp_pos := by intro i r; fin_cases i <;> fin_cases r <;> norm_num
  km_pos := by intro i r; fin_cases i <;> fin_cases r <;> norm_num
  β := ![![(1 / 2 : ℝ), 0], ![0, 0]]
  β_mem := by intro i r; fin_cases i <;> fin_cases r <;> norm_num [Set.mem_Icc]
  z := ![![1, 0], ![0, 0]]

def hFold (a x : ℝ) : ℝ := Real.log (x / (1 - x)) - a * x

def twoIntermState (x : ℝ) : Fin 2 → ℝ := ![x, (1 - x) / 2]

def foldXMinus (a : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 / a)) / 2

def foldXPlus (a : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 / a)) / 2

def foldEtaLower (a : ℝ) : ℝ := 2 * (3 + hFold a (foldXPlus a))

def foldEtaUpper (a : ℝ) : ℝ := 2 * (3 + hFold a (foldXMinus a))

/-- Positive discriminant additionally excludes a stable focus or repeated eigenvalue. -/
def IsStableNode (J : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Matrix.trace J < 0 ∧ Matrix.det J > 0 ∧ (Matrix.trace J) ^ 2 - 4 * Matrix.det J > 0

def HasExactlyThreeOpenSteadyStates (a η : ℝ)
    (θ₁ θ₂ θ₃ : Fin 2 → ℝ) : Prop :=
  θ₁ ≠ θ₂ ∧ θ₂ ≠ θ₃ ∧ θ₁ ≠ θ₃ ∧
  ReducedOpenSimplex θ₁ ∧ twoIntermVF a η θ₁ = 0 ∧
  ReducedOpenSimplex θ₂ ∧ twoIntermVF a η θ₂ = 0 ∧
  ReducedOpenSimplex θ₃ ∧ twoIntermVF a η θ₃ = 0 ∧
  ∀ θ, ReducedOpenSimplex θ → twoIntermVF a η θ = 0 →
    θ = θ₁ ∨ θ = θ₂ ∨ θ = θ₃

/-- Left/right zero eigenvectors, nonzero parameter unfolding, and nonzero
quadratic center-direction term are the full two-dimensional fold conditions. -/
def IsNondegenerateSaddleNode (a η : ℝ) (θ : Fin 2 → ℝ) : Prop :=
  ReducedOpenSimplex θ ∧ twoIntermVF a η θ = 0 ∧
  Matrix.det (twoIntermJac a η θ) = 0 ∧ Matrix.trace (twoIntermJac a η θ) < 0 ∧
  ∃ p q : Fin 2 → ℝ,
    p ≠ 0 ∧ q ≠ 0 ∧ dotProduct p q = 1 ∧
    twoIntermJac a η θ *ᵥ q = 0 ∧ (twoIntermJac a η θ).transpose *ᵥ p = 0 ∧
    dotProduct p (deriv (fun e : ℝ => twoIntermVF a e θ) η) ≠ 0 ∧
    dotProduct p
      (deriv (fun t : ℝ => deriv (fun u : ℝ => twoIntermVF a η (θ + u • q)) t) 0) ≠ 0

end
end Papers.FrumkinMultistationarity
