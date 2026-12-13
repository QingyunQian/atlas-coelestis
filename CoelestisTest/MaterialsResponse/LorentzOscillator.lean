import Coelestis.MaterialsResponse.LorentzOscillator

/-!
# Tests for MR-06 · Lorentz oscillator

A driven harmonic solution with nonzero drive and positive parameters witnesses the ODE
assumptions. The static and resonant permittivities are checked directly from its definition.
-/

namespace Coelestis.MaterialsResponse

open Complex

-- At zero frequency with ω₀ = 2 and S = 4, the relative permittivity is 2.
example : lorentzEps 2 3 4 0 = 2 := by
  norm_num [lorentzEps]

-- At resonance with γ = 2 and S = 2, the response is 1 + i.
example : lorentzEps 1 2 2 1 = 1 + I := by
  apply Complex.ext <;>
    norm_num [lorentzEps, pow_two, Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]

example :
    ∃ γ S E₀ ε : ℂ, γ = 2 ∧ S = 2 ∧ E₀ ≠ 0 ∧
      (∀ t : ℝ, HasDerivAt (deriv (lorentzHarmonic 1 ((ε - 1) * E₀)))
        (S * lorentzHarmonic 1 E₀ t -
          γ * deriv (lorentzHarmonic 1 ((ε - 1) * E₀)) t -
          lorentzHarmonic 1 ((ε - 1) * E₀) t) t) := by
  refine ⟨2, 2, 1, lorentzEps 1 2 2 1, rfl, rfl, one_ne_zero, ?_⟩
  simpa only [ofReal_ofNat, ofReal_one, one_pow, one_mul] using
    (lorentz_ode_iff (ω₀ := 1) (γ := 2) zero_lt_one (by norm_num) 2 1
      (E₀ := 1) one_ne_zero _).2 rfl

end Coelestis.MaterialsResponse
