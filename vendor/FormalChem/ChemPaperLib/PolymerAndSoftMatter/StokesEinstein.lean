import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Stokes–Einstein diffusion

For an isolated sphere in a Newtonian fluid, the ratio of the positional variance
to the relaxation time in a harmonic trap determines the diffusion coefficient.
The trap stiffness cancels from this ratio. Isotropy gives the same mean square
displacement along each of the three Cartesian axes.
-/

namespace ChemPaperLib.PolymerAndSoftMatter.StokesEinstein

noncomputable section

/-- Positive thermal, hydrodynamic, and trap parameters for a Brownian sphere. -/
structure ModelAssumptions where
  k : ℝ
  k_pos : 0 < k
  T : ℝ
  T_pos : 0 < T
  eta : ℝ
  eta_pos : 0 < eta
  a : ℝ
  a_pos : 0 < a
  kappa : ℝ
  kappa_pos : 0 < kappa

/-- Stokes friction coefficient of a sphere of radius `a` in a fluid of viscosity `eta`. -/
def dragCoefficient (eta a : ℝ) : ℝ := 6 * Real.pi * eta * a

/-- Magnitude of the Stokes drag on a sphere moving at speed `v`. -/
def stokesDrag (eta a v : ℝ) : ℝ := dragCoefficient eta a * v

/-- Mechanical mobility, the terminal velocity per unit applied force. -/
def mobility (eta a : ℝ) : ℝ := 1 / dragCoefficient eta a

/-- Equilibrium positional variance along one axis in a harmonic trap of stiffness `kappa`. -/
def trapVariance (k T kappa : ℝ) : ℝ := k * T / kappa

/-- Overdamped relaxation time of the trapped particle. -/
def relaxationTime (eta a kappa : ℝ) : ℝ := dragCoefficient eta a / kappa

/-- Diffusion coefficient obtained from the ratio of stationary variance to relaxation time. -/
def diffusionCoefficient (k T eta a kappa : ℝ) : ℝ :=
  trapVariance k T kappa / relaxationTime eta a kappa

/-- Mean square displacement along one Cartesian axis after time `t`. -/
def perAxisMSD (D t : ℝ) : ℝ := 2 * D * t

/-- Mean square displacement summed over the three Cartesian axes. -/
def meanSquareDisplacement (D t : ℝ) : ℝ := ∑ _ : Fin 3, perAxisMSD D t

/-- Time at which the mean square displacement reaches `r ^ 2`. -/
def diffusionTime (D r : ℝ) : ℝ := r ^ 2 / (6 * D)

/-- Hydrodynamic radius inferred from a measured diffusion coefficient. -/
def einsteinRadius (k T eta D : ℝ) : ℝ := k * T / (6 * Real.pi * eta * D)

theorem stokesDrag_pos {eta a v : ℝ} (heta : 0 < eta) (ha : 0 < a) (hv : 0 < v) :
    0 < stokesDrag eta a v := by
  unfold stokesDrag dragCoefficient
  positivity

theorem terminalVelocity_eq_mobility_mul_force {eta a v F : ℝ} (heta : 0 < eta) (ha : 0 < a)
    (hbal : stokesDrag eta a v = F) : v = mobility eta a * F := by
  have hdrag : 0 < dragCoefficient eta a := by unfold dragCoefficient; positivity
  rw [← hbal, stokesDrag, mobility, ← mul_assoc, one_div_mul_cancel hdrag.ne', one_mul]

theorem mobility_pos {eta a : ℝ} (heta : 0 < eta) (ha : 0 < a) : 0 < mobility eta a := by
  unfold mobility dragCoefficient
  positivity

theorem diffusionCoefficient_pos {k T eta a kappa : ℝ} (hk : 0 < k) (hT : 0 < T) (heta : 0 < eta)
    (ha : 0 < a) (hkappa : 0 < kappa) : 0 < diffusionCoefficient k T eta a kappa := by
  unfold diffusionCoefficient trapVariance relaxationTime dragCoefficient
  positivity

/-- The Einstein relation follows by cancelling the trap stiffness in the fluctuation balance. -/
theorem einstein_relation {k T eta a kappa : ℝ} (hkappa : 0 < kappa) :
    diffusionCoefficient k T eta a kappa = mobility eta a * k * T := by
  unfold diffusionCoefficient trapVariance relaxationTime mobility
  rw [div_div_div_cancel_right₀ hkappa.ne', div_eq_mul_inv, one_div]
  ring

/-- The Einstein relation with the Stokes friction coefficient for a sphere. -/
theorem stokesEinstein {k T eta a kappa : ℝ} (hkappa : 0 < kappa) :
    diffusionCoefficient k T eta a kappa = k * T / (6 * Real.pi * eta * a) := by
  exact div_div_div_cancel_right₀ hkappa.ne' _ _

theorem meanSquareDisplacement_eq_six_mul_D_mul {D t : ℝ} :
    meanSquareDisplacement D t = 6 * D * t := by
  simp [meanSquareDisplacement, perAxisMSD]
  ring

theorem meanSquareDisplacement_strictMono_t {D t₁ t₂ : ℝ} (hD : 0 < D) (h : t₁ < t₂) :
    meanSquareDisplacement D t₁ < meanSquareDisplacement D t₂ := by
  simp only [meanSquareDisplacement_eq_six_mul_D_mul]
  exact mul_lt_mul_of_pos_left h (by positivity)

theorem diffusion_strictMono_T {k eta a T₁ T₂ kappa : ℝ} (hk : 0 < k) (heta : 0 < eta) (ha : 0 < a)
    (hkappa : 0 < kappa) (h : T₁ < T₂) :
    diffusionCoefficient k T₁ eta a kappa < diffusionCoefficient k T₂ eta a kappa := by
  simp only [stokesEinstein hkappa]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hk) (by positivity)

theorem diffusion_strictAnti_radius {k T eta a₁ a₂ kappa : ℝ} (hk : 0 < k) (hT : 0 < T)
    (heta : 0 < eta) (h₁ : 0 < a₁) (h : a₁ < a₂) (hkappa : 0 < kappa) :
    diffusionCoefficient k T eta a₂ kappa < diffusionCoefficient k T eta a₁ kappa := by
  simp only [stokesEinstein hkappa]
  exact div_lt_div_of_pos_left (mul_pos hk hT) (by positivity) (mul_lt_mul_of_pos_left h (by positivity))

theorem diffusion_strictAnti_viscosity {k T eta₁ eta₂ a kappa : ℝ} (hk : 0 < k) (hT : 0 < T)
    (ha : 0 < a) (h₁ : 0 < eta₁) (h : eta₁ < eta₂) (hkappa : 0 < kappa) :
    diffusionCoefficient k T eta₂ a kappa < diffusionCoefficient k T eta₁ a kappa := by
  simp only [stokesEinstein hkappa]
  apply div_lt_div_of_pos_left (mul_pos hk hT) (by positivity)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h (by positivity)) ha

theorem diffusionTime_pos {D r : ℝ} (hD : 0 < D) (hr : 0 < r) : 0 < diffusionTime D r := by
  unfold diffusionTime
  positivity

theorem diffusionTime_strictAnti_D {r D₁ D₂ : ℝ} (hr : 0 < r) (h₁ : 0 < D₁) (h : D₁ < D₂) :
    diffusionTime D₂ r < diffusionTime D₁ r := by
  unfold diffusionTime
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (mul_lt_mul_of_pos_left h (by norm_num))

theorem einsteinRadius_identifies_radius {k T eta a kappa : ℝ} (hk : 0 < k) (hT : 0 < T)
    (heta : 0 < eta) (ha : 0 < a) (hkappa : 0 < kappa) :
    einsteinRadius k T eta (diffusionCoefficient k T eta a kappa) = a := by
  rw [einsteinRadius, stokesEinstein hkappa]
  field_simp

theorem einsteinRadius_strictAnti_D {k T eta D₁ D₂ : ℝ} (hk : 0 < k) (hT : 0 < T) (heta : 0 < eta)
    (h₁ : 0 < D₁) (h : D₁ < D₂) : einsteinRadius k T eta D₂ < einsteinRadius k T eta D₁ := by
  unfold einsteinRadius
  exact div_lt_div_of_pos_left (mul_pos hk hT) (by positivity) (mul_lt_mul_of_pos_left h (by positivity))

theorem modelAssumptions_bridge (M : ModelAssumptions) :
    0 < mobility M.eta M.a ∧
      diffusionCoefficient M.k M.T M.eta M.a M.kappa = mobility M.eta M.a * M.k * M.T ∧
      0 < meanSquareDisplacement (diffusionCoefficient M.k M.T M.eta M.a M.kappa) 1 := by
  refine ⟨mobility_pos M.eta_pos M.a_pos, einstein_relation M.kappa_pos, ?_⟩
  rw [meanSquareDisplacement_eq_six_mul_D_mul, mul_one]
  exact mul_pos (by norm_num) (diffusionCoefficient_pos M.k_pos M.T_pos M.eta_pos M.a_pos M.kappa_pos)

end
end ChemPaperLib.PolymerAndSoftMatter.StokesEinstein
