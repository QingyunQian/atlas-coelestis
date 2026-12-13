import Conjectures.PerdewSunFx.Sub120.Sub120Model
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120
open MeasureTheory
open scoped ENNReal
noncomputable section

private abbrev scale : ℝ := 743903701/1000000000
abbrev coefficient : ℝ := 55792777517/50000000000

theorem exchange_of_envelope (henv : ∀ {a b : ℝ}, 0 < b → b ≤ a →
    a^3*b^3*(1-a-b+correction (pairs channels) a b) ≤ radial sub120Knots a+radial sub120Knots b) {N : ℕ} (φ : SlaterOrbitals N) :
    negExchangeEnergy φ ≤ ENNReal.ofReal coefficient * densityFourThirds (density φ) := by
  have J := sub120Knots.rad_moment 0 657925 262144 0 sub120Knots_ok
  have moment : (∫ z : Point3, radial sub120Knots ‖z‖ / ‖z‖^7) =
      4*Real.pi*(422105886485653/25769803776000000) := by
    rw [radial,J.2,sub120Knots_num]
    norm_num
  have bound := scaleLocalized_exchange_bound_of_profiles
    (Finset.univ : Finset (Fin channels.length)) (fun i => win channels[i])
    (fun _ => 1/100) (fun _ => 1) (fun i => winB channels[i]) (fun i => (channels[i].amp:ℝ)/8589934592)
    (fun i _ => win_meas _) (fun i _ => win_bdd _) (fun _ _ => by norm_num)
    (fun _ _ => zero_lt_one) (fun _ _ => by positivity)
    (fun i _ => win_supp sub120Channels_ok (List.getElem_mem i.isLt))
    (radial sub120Knots) (sub120Knots.rad_meas ..) (fun r => sub120Knots.rad_nonneg 0 657925 262144 0 r) J.1
    (fun a b bp ba => by
      simp only [div_mul_eq_mul_div]
      rw [profile_sum sub120Channels_ok (bp.le.trans ba)]
      exact henv bp ba) φ (lam := scale) (by norm_num [scale])
  apply bound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal _) _)
  rw [moment]
  unfold scale coefficient
  calc
    _ ≤ 743903701/1000000000+4*(3.141592654:ℝ)*(422105886485653/25769803776000000)/(743903701/1000000000)^2 := by
      gcongr
      linarith only [Real.pi_lt_d20]
    _ ≤ _ := by norm_num

end
end PerdewSunFx.Sub120
