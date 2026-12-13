import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# CR-11 · Finite-dimensional MCSCF stationarity

Use a complex CI coefficient space and an isometric embedding `J` into the finite-dimensional
many-electron Hilbert space. The Hamiltonian `H` is self-adjoint. The allowed infinitesimal orbital
rotations are a supplied real subspace of skew-adjoint operators on the many-electron space.
For a CASSCF interpretation, `J` and the generators are those for the chosen active space and
orbital parametrization. Their construction from spin-orbital excitation operators and the
inactive, active and virtual partition is outside the statement.

At a unit coefficient vector `c`, differentiate the normalized energy in simultaneous
orbital and coefficient directions using `exp(t K) J(c + t d)`. Skew-adjointness converts the
orbital contribution into the expectation of `[H,K]`. The coefficient contribution is paired
with the residual of the compressed Hamiltonian `J† H J`. Choosing the residual itself as
a variation proves the CI equation when all these directional derivatives vanish.
The result concerns a single state and first-order stationarity at the reference orbitals.
-/

namespace Coelestis.Correlation

open ContinuousLinearMap NormedSpace

noncomputable section

variable {C V : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ C] [FiniteDimensional ℂ V]

local instance instCompleteSpaceC : CompleteSpace C := FiniteDimensional.completeSpace ℂ C
local instance instCompleteSpaceV : CompleteSpace V := FiniteDimensional.completeSpace ℂ V

/-- The compression of the ambient Hamiltonian to the chosen CI configuration space. -/
def mcscfCI (J : C →ₗᵢ[ℂ] V) (H : V →L[ℂ] V) : C →L[ℂ] C :=
  J.toContinuousLinearMap.adjoint.comp (H.comp J.toContinuousLinearMap)

/-- Normalized energy after rotating the embedded CI vector by the many-electron generator `K`.
For skew-adjoint `K`, the squared norm of the rotated state is exactly `‖c‖²`. -/
def mcscfEnergy (J : C →ₗᵢ[ℂ] V) (H K : V →L[ℂ] V) (t : ℝ) (c : C) : ℝ :=
  let ψ := exp (t • K) (J c)
  (inner ℂ ψ (H ψ)).re / ‖c‖ ^ 2

/-- Real expectation of the commutator `[H,K]` at the reference state. -/
def mcscfOrbitalGradient (J : C →ₗᵢ[ℂ] V) (H K : V →L[ℂ] V) (c : C) : ℝ :=
  (inner ℂ (J c) ((H * K - K * H) (J c))).re

omit [FiniteDimensional ℂ C] in
/-- A skew-adjoint generator preserves normalization along its exponential orbit. -/
theorem mcscf_exp_norm (J : C →ₗᵢ[ℂ] V) {K : V →L[ℂ] V}
    (hK : star K = -K) (t : ℝ) (c : C) :
    ‖exp (t • K) (J c)‖ = ‖c‖ := by
  have ht : t • K ∈ skewAdjoint (V →L[ℂ] V) := by
    rw [skewAdjoint.mem_iff, star_smul, hK, smul_neg]
    rfl
  have hball : t • K ∈ Metric.eball (0 : V →L[ℂ] V)
      (expSeries ℝ (V →L[ℂ] V)).radius := by
    rw [expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hU : exp (t • K) ∈ unitary (V →L[ℂ] V) := by
    rw [Unitary.mem_iff, star_exp, skewAdjoint.mem_iff.mp ht]
    exact ⟨(invertibleExpOfMemBall hball).invOf_mul_self,
      (invertibleExpOfMemBall hball).mul_invOf_self⟩
  rw [norm_map_of_mem_unitary hU, J.norm_map]

private theorem mcscf_coefficientLine_hasDerivAt (c d : C) :
    HasDerivAt (fun t : ℝ => c + t • d) d 0 := by
  convert (hasDerivAt_const (x := (0 : ℝ)) (c := c)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const d) using 1
  · funext t
    simp
  · simp

private theorem mcscf_state_hasDerivAt (J : C →ₗᵢ[ℂ] V) (K : V →L[ℂ] V) (c d : C) :
    HasDerivAt (fun t : ℝ => exp (t • K) (J (c + t • d))) (J d + K (J c)) 0 := by
  have hline := mcscf_coefficientLine_hasDerivAt c d
  have hJ := ((J.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0 hline
  have hExp : HasDerivAt (fun t : ℝ => exp (t • K)) K 0 := by
    simpa using hasDerivAt_exp_smul_const K (0 : ℝ)
  let restrict := restrictScalarsL ℂ V V ℝ ℝ
  have hExpReal := restrict.hasFDerivAt.comp_hasDerivAt 0 hExp
  simpa [restrict, add_comm] using hExpReal.clm_apply hJ

private theorem mcscf_expectation_hasDerivAt {ψ : ℝ → V} {v : V} {H : V →L[ℂ] V}
    (hH : IsSelfAdjoint H) (hψ : HasDerivAt ψ v 0) :
    HasDerivAt (fun t => (inner ℂ (ψ t) (H (ψ t))).re)
      (2 * (inner ℂ v (H (ψ 0))).re) 0 := by
  have hHp := (H.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hψ
  let : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  have h := hψ.inner ℝ hHp
  have hsym := isSelfAdjoint_iff_isSymmetric.mp hH
  have hRe : (inner ℂ (ψ 0) (H v)).re = (inner ℂ v (H (ψ 0))).re := by
    have hs : inner ℂ (H (ψ 0)) v = inner ℂ (ψ 0) (H v) := hsym (ψ 0) v
    rw [← hs]
    exact inner_re_symm (𝕜 := ℂ) _ _
  change HasDerivAt (fun t => (inner ℂ (ψ t) (H (ψ t))).re)
    ((inner ℂ (ψ 0) (H v)).re + (inner ℂ v (H (ψ 0))).re) 0 at h
  simpa [hRe, two_mul] using h

/-- Directional derivative of the normalized energy. The coefficient term contains the residual
of the compressed CI eigenproblem and the orbital term is the generalized Brillouin gradient. -/
theorem mcscf_energy_hasDerivAt (J : C →ₗᵢ[ℂ] V) {H K : V →L[ℂ] V}
    (hH : IsSelfAdjoint H) (hK : star K = -K) {c : C} (hc : ‖c‖ = 1) (d : C) :
    HasDerivAt (fun t : ℝ => mcscfEnergy J H K t (c + t • d))
      (mcscfOrbitalGradient J H K c +
        2 * (inner ℂ d (mcscfCI J H c - mcscfEnergy J H 0 0 c • c)).re) 0 := by
  have hstate := mcscf_state_hasDerivAt J K c d
  have hnum := mcscf_expectation_hasDerivAt hH hstate
  have hline := mcscf_coefficientLine_hasDerivAt c d
  let : InnerProductSpace ℝ C := InnerProductSpace.complexToReal
  have hden : HasDerivAt (fun t : ℝ => ‖c + t • d‖ ^ 2) (2 * (inner ℂ d c).re) 0 := by
    have hn := hline.norm_sq
    simp only [zero_smul, add_zero] at hn
    change HasDerivAt (fun t : ℝ => ‖c + t • d‖ ^ 2) (2 * inner ℝ d c) 0
    rw [real_inner_comm c d]
    exact hn
  have hderiv := hnum.div hden (by simp [hc])
  simp only [zero_smul, add_zero, exp_zero, one_def, id_apply, inner_add_left, Complex.add_re,
    hc, one_pow, mul_one, div_one] at hderiv
  have horb : mcscfOrbitalGradient J H K c = 2 * (inner ℂ (K (J c)) (H (J c))).re := by
    have hskew : inner ℂ (J c) (K (H (J c))) = -inner ℂ (K (J c)) (H (J c)) := by
      have h := adjoint_inner_right K (J c) (H (J c))
      rw [← star_eq_adjoint, hK, neg_apply, inner_neg_right] at h
      rw [← h, neg_neg]
    have hsym := isSelfAdjoint_iff_isSymmetric.mp hH
    have hre : (inner ℂ (J c) (H (K (J c)))).re =
        (inner ℂ (K (J c)) (H (J c))).re := by
      have hs : inner ℂ (H (J c)) (K (J c)) = inner ℂ (J c) (H (K (J c))) :=
        hsym (J c) (K (J c))
      rw [← hs]
      exact inner_re_symm (𝕜 := ℂ) _ _
    simp [mcscfOrbitalGradient, sub_apply, mul_apply_eq_comp, inner_sub_right, hskew, hre, two_mul]
  have hCI : inner ℂ d (mcscfCI J H c) = inner ℂ (J d) (H (J c)) := by
    simp [mcscfCI, adjoint_inner_right]
  have hE : mcscfEnergy J H 0 0 c = (inner ℂ (J c) (H (J c))).re := by
    simp [mcscfEnergy, hc]
  change HasDerivAt (fun t : ℝ => mcscfEnergy J H K t (c + t • d)) _ 0 at hderiv
  convert hderiv using 1
  rw [horb, hE, inner_sub_right, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, hCI]
  simp only [Complex.sub_re, Complex.mul_re, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- First-order joint stationarity at unit `c` is equivalent to the CI eigenproblem at its
reference energy and vanishing orbital gradient on every allowed real rotation direction. -/
theorem mcscf_stationary_iff (J : C →ₗᵢ[ℂ] V) {H : V →L[ℂ] V}
    (hH : IsSelfAdjoint H) (rotations : Submodule ℝ (V →L[ℂ] V))
    (hRot : ∀ K ∈ rotations, star K = -K) {c : C} (hc : ‖c‖ = 1) :
    (∀ K ∈ rotations, ∀ d : C,
      HasDerivAt (fun t : ℝ => mcscfEnergy J H K t (c + t • d)) 0 0) ↔
    mcscfCI J H c = mcscfEnergy J H 0 0 c • c ∧
      ∀ K ∈ rotations, mcscfOrbitalGradient J H K c = 0 := by
  constructor
  · intro hstat
    have hOrb (K) (hK : K ∈ rotations) : mcscfOrbitalGradient J H K c = 0 := by
      simpa using (mcscf_energy_hasDerivAt J hH (hRot K hK) hc (0 : C)).unique (hstat K hK 0)
    refine ⟨?_, hOrb⟩
    let r := mcscfCI J H c - mcscfEnergy J H 0 0 c • c
    have h := (mcscf_energy_hasDerivAt J hH (hRot 0 rotations.zero_mem) hc r).unique
      (hstat 0 rotations.zero_mem r)
    change mcscfOrbitalGradient J H 0 c + 2 * (inner ℂ r r).re = 0 at h
    rw [hOrb 0 rotations.zero_mem, zero_add] at h
    change 2 * RCLike.re (inner ℂ r r) = 0 at h
    rw [← norm_sq_eq_re_inner] at h
    exact sub_eq_zero.mp (show r = 0 from norm_eq_zero.mp (by nlinarith [norm_nonneg r]))
  · rintro ⟨hCI, hOrb⟩ K hK d
    simpa [hOrb K hK, hCI] using mcscf_energy_hasDerivAt J hH (hRot K hK) hc d

end

end Coelestis.Correlation
