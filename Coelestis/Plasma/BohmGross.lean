import Coelestis.Plasma.LangmuirOscillation

/-!
# PL-09 · Bohm–Gross dispersion in a warm electron fluid

Consider a one-dimensional electrostatic electron fluid linearized about a homogeneous
density `n₀` with zero flow and electric field. The ions provide a stationary neutralizing
background. Electron charge is `-e`, electron mass is `m`, and vacuum permittivity is `ε₀`.
The adiabatic closure is `δp = 3 m vTh² δn`, with the one-dimensional convention
`vTh² = k_B Tₑ / m`.

The plane-wave amplitudes of density, velocity and electric field are complex coefficients
of `exp(i(kx - ωt))`. The linearized equations are
* `∂ₜ δn + n₀ ∂ₓ u = 0`,
* `m ∂ₜ u = -e E - (3 m vTh² / n₀) ∂ₓ δn`,
* `ε₀ ∂ₓ E = -e δn`.

Substituting `∂ₜ ↦ -iω` and `∂ₓ ↦ ik` in the linearized continuity,
momentum and Gauss equations gives `WarmElectronMode`, after canceling nonzero constants
and clearing the physical denominators. For real `k ≠ 0` and `ω`, eliminating velocity
and field gives the dispersion relation. Conversely, at a frequency satisfying the relation,
the equations reconstruct velocity and field with density amplitude set to one.

This algebraic result is exact within the warm-fluid closure. The kinetic dispersion
relation and Landau damping require a velocity distribution and lie outside this model.
The cold limit is included by allowing `vTh = 0`.

Catalogue id: PL-09.
-/

namespace Coelestis.Plasma

/-- The continuity, momentum and Gauss relations for a warm-fluid plane wave. -/
def WarmElectronMode (n₀ e ε₀ m vTh k ω : ℝ) (N U E : ℂ) : Prop :=
  (ω : ℂ) * N = (k : ℂ) * (n₀ : ℂ) * U ∧
  (m : ℂ) * (n₀ : ℂ) * (ω : ℂ) * U =
    -(e : ℂ) * (n₀ : ℂ) * Complex.I * E +
      3 * (m : ℂ) * (vTh : ℂ) ^ 2 * (k : ℂ) * N ∧
  (ε₀ : ℂ) * (k : ℂ) * Complex.I * E = -(e : ℂ) * N

/-- A nontrivial plane wave exists exactly at the Bohm–Gross frequency squared. -/
theorem bohm_gross_dispersion (n₀ e ε₀ m vTh k ω : ℝ)
    (hn₀ : 0 < n₀) (_he : 0 < e) (hε₀ : 0 < ε₀) (hm : 0 < m)
    (_hvTh : 0 ≤ vTh) (hk : k ≠ 0) :
    (∃ N U E : ℂ, (N ≠ 0 ∨ U ≠ 0 ∨ E ≠ 0) ∧ WarmElectronMode n₀ e ε₀ m vTh k ω N U E) ↔
      ω ^ 2 = plasmaFreqSq n₀ e ε₀ m + 3 * k ^ 2 * vTh ^ 2 := by
  have hn₀C : (n₀ : ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
  have hε₀C : (ε₀ : ℂ) ≠ 0 := by exact_mod_cast hε₀.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  constructor
  · rintro ⟨N, U, E, hMode, hCont, hMom, hGauss⟩
    have hN : N ≠ 0 := by
      intro hN
      have hU : U = 0 := by simpa [hN, mul_eq_zero, hkC, hn₀C] using hCont.symm
      have hE : E = 0 := by
        simpa [hN, mul_eq_zero, hε₀C, hkC, Complex.I_ne_zero] using hGauss
      simp [hN, hU, hE] at hMode
    have hElim :
        ((ε₀ : ℂ) * (m : ℂ) * ((ω : ℂ) ^ 2 - 3 * (k : ℂ) ^ 2 * (vTh : ℂ) ^ 2)) * N =
          ((n₀ : ℂ) * (e : ℂ) ^ 2) * N := by
      linear_combination (ε₀ : ℂ) * (k : ℂ) * hMom +
        (ε₀ : ℂ) * (m : ℂ) * (ω : ℂ) * hCont - (e : ℂ) * (n₀ : ℂ) * hGauss
    have hCleared : ε₀ * m * (ω ^ 2 - 3 * k ^ 2 * vTh ^ 2) = n₀ * e ^ 2 := by
      exact_mod_cast mul_right_cancel₀ hN hElim
    unfold plasmaFreqSq
    apply sub_eq_iff_eq_add.mp
    apply (eq_div_iff (mul_ne_zero hε₀.ne' hm.ne')).mpr
    linear_combination hCleared
  · intro hDisp
    have hCleared : (ω : ℂ) ^ 2 =
        (n₀ : ℂ) * (e : ℂ) ^ 2 / ((ε₀ : ℂ) * (m : ℂ)) +
          3 * (k : ℂ) ^ 2 * (vTh : ℂ) ^ 2 := by
      unfold plasmaFreqSq at hDisp
      exact_mod_cast hDisp
    refine ⟨1, (ω : ℂ) / ((k : ℂ) * (n₀ : ℂ)),
      Complex.I * (e : ℂ) / ((ε₀ : ℂ) * (k : ℂ)), Or.inl one_ne_zero, ?_, ?_, ?_⟩
    · field_simp
    · field_simp at hCleared ⊢
      linear_combination hCleared + (n₀ : ℂ) * (e : ℂ) ^ 2 * Complex.I_sq
    · field_simp
      linear_combination Complex.I_sq

end Coelestis.Plasma
