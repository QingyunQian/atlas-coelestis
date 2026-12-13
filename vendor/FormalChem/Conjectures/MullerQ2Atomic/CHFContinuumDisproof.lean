import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

/-!
# CHF variational counterexamples for hydrogen systems

All energies are electronic Hartrees. The continuum interfaces below describe
localized hydrogen quadratic forms, the spin-orthogonal STO trial, and the
cutoff hydrogen orbitals. Ground energies and trial energies are compared by
taking infima over their respective admissible states.
-/

namespace CHFContinuumDisproof

open scoped BigOperators Topology
open MeasureTheory Set

noncomputable def chfWeight (n : ℝ) : ℝ := Real.sqrt (n * (1 - n))

theorem occupation_split (n : ℝ) (hn : n ∈ Icc (0 : ℝ) 1) :
    n ^ 2 + chfWeight n ^ 2 = n := by
  rw [chfWeight, Real.sq_sqrt (mul_nonneg hn.1 (sub_nonneg.mpr hn.2))]
  ring

theorem occupation_polynomial (n : ℝ) : n ^ 2 + n * (1 - n) = n := by ring

theorem occupation_le_sqrt (n : ℝ) (hn : n ∈ Icc (0 : ℝ) 1) : n ≤ Real.sqrt n := by
  calc
    n = Real.sqrt (n^2) := (Real.sqrt_sq hn.1).symm
    _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by
      nlinarith [mul_nonneg hn.1 (sub_nonneg.mpr hn.2)])

private theorem exchange_coefficients (x y : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    x * y ≤ x * y + chfWeight x * chfWeight y ∧
    x * y + chfWeight x * chfWeight y ≤ Real.sqrt x * Real.sqrt y := by
  have hxn : 0 ≤ chfWeight x := Real.sqrt_nonneg _
  have hyn : 0 ≤ chfWeight y := Real.sqrt_nonneg _
  have hxy : 0 ≤ x * y + chfWeight x * chfWeight y :=
    add_nonneg (mul_nonneg hx.1 hy.1) (mul_nonneg hxn hyn)
  have hsq : (x * y + chfWeight x * chfWeight y)^2 ≤ x * y := by
    have h := sq_nonneg (x * chfWeight y - y * chfWeight x)
    nlinarith only [h, congrArg (fun z : ℝ => z * (y^2 + chfWeight y^2))
      (occupation_split x hx), congrArg (fun z : ℝ => x * z) (occupation_split y hy)]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hxn hyn), ?_⟩
  calc
    _ = Real.sqrt ((x*y + chfWeight x*chfWeight y)^2) := (Real.sqrt_sq hxy).symm
    _ ≤ Real.sqrt (x*y) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_mul hx.1 y

/-- The argument `base` is the common one-body plus direct energy. -/
noncomputable def exchangeEnergy {ι : Type*} [Fintype ι]
    (base : ℝ) (K coeff : ι → ι → ℝ) : ℝ :=
  base - (∑ i, ∑ j, K i j * coeff i j) / 2

theorem finite_rank_functional_ordering {ι : Type*} [Fintype ι] (base : ℝ)
    (K : ι → ι → ℝ) (n : ι → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hn : ∀ i, n i ∈ Icc (0 : ℝ) 1) :
    exchangeEnergy base K (fun i j => Real.sqrt (n i) * Real.sqrt (n j)) ≤
      exchangeEnergy base K (fun i j => n i * n j + chfWeight (n i) * chfWeight (n j)) ∧
    exchangeEnergy base K (fun i j => n i * n j + chfWeight (n i) * chfWeight (n j)) ≤
      exchangeEnergy base K (fun i j => n i * n j) := by
  constructor <;> unfold exchangeEnergy <;> apply sub_le_sub_left <;>
    apply div_le_div_of_nonneg_right _ (by norm_num)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (exchange_coefficients _ _ (hn i) (hn j)).2 (hK i j)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (exchange_coefficients _ _ (hn i) (hn j)).1 (hK i j)

/-- A spatial orbital of total occupation `rho`, shared equally by its two spins. -/
theorem single_site_self_interaction (rho J : ℝ) (h : rho ∈ Icc (0 : ℝ) 2) :
    rho^2 * J / 2 - (rho/2)^2 * J - chfWeight (rho/2)^2 * J =
      rho * (rho - 1) * J / 2 := by
  have hs := occupation_split (rho/2) ⟨by linarith [h.1], by linarith [h.2]⟩
  linear_combination -J * hs

theorem single_site_self_interaction_neg (rho J : ℝ) (h : rho ∈ Ioo (0 : ℝ) 1)
    (hJ : 0 < J) :
    rho^2 * J / 2 - (rho/2)^2 * J - chfWeight (rho/2)^2 * J < 0 := by
  rw [single_site_self_interaction rho J ⟨h.1.le, by linarith [h.2]⟩]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg h.1 (sub_neg.mpr h.2)) hJ) (by norm_num)

/-- The pointwise IMS kinetic identity for a two-function partition of unity.
`g, d₁, d₂` are the components of the gradients of the state and cutoffs. The
second hypothesis is the differentiated partition identity. -/
theorem ims_gradient_identity {ι : Type*} [Fintype ι] (f c₁ c₂ : ℝ)
    (g d₁ d₂ : ι → ℝ) (h : c₁^2 + c₂^2 = 1)
    (hd : ∀ i, c₁ * d₁ i + c₂ * d₂ i = 0) :
    (∑ i, ((c₁ * g i + f * d₁ i)^2 + (c₂ * g i + f * d₂ i)^2)) =
      (∑ i, (g i)^2) + f^2 * ∑ i, ((d₁ i)^2 + (d₂ i)^2) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (g i)^2 * h + 2 * g i * f * hd i

theorem ims_differentiated_partition (c₁ c₂ : ℝ → ℝ) (x : ℝ)
    (hc₁ : DifferentiableAt ℝ c₁ x) (hc₂ : DifferentiableAt ℝ c₂ x)
    (hpartition : ∀ y, c₁ y^2 + c₂ y^2 = 1) :
    c₁ x * deriv c₁ x + c₂ x * deriv c₂ x = 0 := by
  have hzero : HasDerivAt (fun y => c₁ y^2 + c₂ y^2) 0 x := by
    rw [show (fun y => c₁ y^2 + c₂ y^2) = fun _ => (1 : ℝ) from funext hpartition]
    exact hasDerivAt_const x 1
  have h := ((hc₁.hasDerivAt.pow 2).add (hc₂.hasDerivAt.pow 2)).unique hzero
  norm_num at h
  linarith

theorem ims_trigonometric_gradient {ι : Type*} [Fintype ι] (θ : ℝ) (dθ : ι → ℝ) :
    (∀ i, Real.cos θ * (-Real.sin θ * dθ i) + Real.sin θ * (Real.cos θ * dθ i) = 0) ∧
    (∑ i, ((-Real.sin θ * dθ i)^2 + (Real.cos θ * dθ i)^2)) = ∑ i, (dθ i)^2 := by
  constructor
  · intro i
    ring
  · apply Finset.sum_congr rfl
    intro i _
    linear_combination (dθ i)^2 * Real.sin_sq_add_cos_sq θ

theorem ims_trigonometric_partition_derivatives (θ : ℝ → ℝ) (x : ℝ)
    (hθ : DifferentiableAt ℝ θ x) :
    deriv (fun y => Real.cos (θ y)) x = -Real.sin (θ x) * deriv θ x ∧
    deriv (fun y => Real.sin (θ y)) x = Real.cos (θ x) * deriv θ x := by
  exact ⟨(hθ.hasDerivAt.cos).deriv, (hθ.hasDerivAt.sin).deriv⟩

/-- `w` is the local potential. The partition splits the potential while the
kinetic energy adds the IMS correction. The identities apply to every
gradient component, including components of a complex spinor by realification. -/
theorem ims_pointwise_quadratic_form {ι : Type*} [Fintype ι]
    (w f θ : ℝ) (g dθ : ι → ℝ) :
    (∑ i, ((Real.cos θ * g i + f * (-Real.sin θ * dθ i))^2 +
      (Real.sin θ * g i + f * (Real.cos θ * dθ i))^2)) / 2 +
      w * ((Real.cos θ * f)^2 + (Real.sin θ * f)^2) =
    (∑ i, (g i)^2) / 2 + w * f^2 + f^2 * (∑ i, (dθ i)^2) / 2 := by
  have ht := ims_trigonometric_gradient θ dθ
  have h := ims_gradient_identity f (Real.cos θ) (Real.sin θ) g
    (fun i => -Real.sin θ * dθ i) (fun i => Real.cos θ * dθ i)
    (by linarith [Real.sin_sq_add_cos_sq θ]) ht.1
  rw [ht.2] at h
  rw [h]
  linear_combination (w * f^2) * Real.sin_sq_add_cos_sq θ

noncomputable def imsLower (R L : ℝ) : ℝ :=
  -1/2 - 1/(R/2 - L) - Real.pi^2/(32 * L^2)

/-- Data for localization of a normalized one-electron state, or the sum over
the one-electron marginals of a normalized many-electron state. `mass₁` and
`mass₂` are the squared localized L² norms. `site₁,site₂` integrate the
onsite kinetic and Coulomb form. `far₁,far₂` are remote nuclear attraction
magnitudes, and `correction` integrates half the gradient square sum.
`interaction` is the electron repulsion. The integrated form equality uses
the Sobolev product rule and the pointwise IMS identity above. -/
structure HydrogenIMSData (R L electrons energy : ℝ) where
  mass₁ : ℝ
  mass₂ : ℝ
  site₁ : ℝ
  site₂ : ℝ
  far₁ : ℝ
  far₂ : ℝ
  correction : ℝ
  interaction : ℝ
  mass_partition : mass₁ + mass₂ = electrons
  hydrogen₁ : -mass₁ / 2 ≤ site₁
  hydrogen₂ : -mass₂ / 2 ≤ site₂
  remote₁ : far₁ ≤ mass₁ / (R/2 - L)
  remote₂ : far₂ ≤ mass₂ / (R/2 - L)
  localization : correction ≤ electrons * (Real.pi / (4 * L))^2 / 2
  interaction_nonneg : 0 ≤ interaction
  form_identity : energy = site₁ + site₂ - far₁ - far₂ - correction + interaction

theorem hydrogen_ims_lower {R L electrons energy : ℝ}
    (data : HydrogenIMSData R L electrons energy) :
    electrons * imsLower R L ≤ energy := by
  have hr : data.far₁ + data.far₂ ≤ electrons / (R/2 - L) := by
    calc
      _ ≤ data.mass₁ / (R/2-L) + data.mass₂ / (R/2-L) :=
        add_le_add data.remote₁ data.remote₂
      _ = (data.mass₁+data.mass₂)/(R/2-L) := (add_div _ _ _).symm
      _ = _ := congrArg (fun x : ℝ => x/(R/2-L)) data.mass_partition
  have hc : electrons * (Real.pi / (4 * L))^2 / 2 =
      electrons * (Real.pi^2 / (32 * L^2)) := by ring
  have hl := data.localization
  rw [hc] at hl
  unfold imsLower
  rw [mul_sub, mul_sub, mul_one_div]
  linarith [data.mass_partition, data.hydrogen₁, data.hydrogen₂,
    data.interaction_nonneg, data.form_identity]

/-- The integrated IMS identity on any measure space when the kinetic,
potential and square-gradient correction densities are integrable. -/
theorem ims_integrated_quadratic_form {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (w f θ : X → ℝ) (g dθ : X → ι → ℝ)
    (hform : Integrable (fun x => (∑ i, (g x i)^2)/2 + w x*(f x)^2) μ)
    (hcorrection : Integrable (fun x => (f x)^2*(∑ i, (dθ x i)^2)/2) μ) :
    (∫ x, (∑ i, ((Real.cos (θ x)*g x i + f x*(-Real.sin (θ x)*dθ x i))^2 +
        (Real.sin (θ x)*g x i + f x*(Real.cos (θ x)*dθ x i))^2))/2 +
        w x*((Real.cos (θ x)*f x)^2+(Real.sin (θ x)*f x)^2) ∂μ) =
      (∫ x, (∑ i, (g x i)^2)/2+w x*(f x)^2 ∂μ) +
        ∫ x, (f x)^2*(∑ i, (dθ x i)^2)/2 ∂μ := by
  calc
    _ = ∫ x, ((∑ i, (g x i)^2)/2+w x*(f x)^2) +
      (f x)^2*(∑ i, (dθ x i)^2)/2 ∂μ := by
        exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
          ims_pointwise_quadratic_form (w x) (f x) (θ x) (g x) (dθ x))
    _ = _ := integral_add hform hcorrection

/-- Elementary radial moments used after the angular integral has been
evaluated. -/
theorem hydrogen_radial_moment (n : ℕ) {k : ℝ} (hk : 0 < k) :
    (∫ r in Ioi (0 : ℝ), r^n * Real.exp (-k*r)) = (n.factorial : ℝ)/k^(n+1) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n : ℝ))
    (by norm_num) hn hk
  simp only [div_one, Real.rpow_one, Real.rpow_natCast] at h
  rw [Real.Gamma_nat_eq_factorial n,
    show -((n : ℝ)+1) = -((n+1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hk.le, Real.rpow_natCast] at h
  simpa [div_eq_mul_inv, mul_comm] using h

/-- The 1s same-center Coulomb integral after spherical integration.
The three radial terms come from the potential
`1/r - exp(-2r) * (1 + 1/r)` against the 1s radial density. -/
theorem hydrogen_1s_direct_radial_integral :
    (∫ r in Ioi (0 : ℝ), (4*r*Real.exp (-2*r) -
      4*r^2*Real.exp (-4*r) - 4*r*Real.exp (-4*r))) = 5/8 := by
  have hi (n : ℕ) {k : ℝ} (hk : 0 < k) :
      IntegrableOn (fun r : ℝ => r^n * Real.exp (-k*r)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (b := k) (p := 1) (s := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num) hk
    simpa [Real.rpow_natCast, Real.rpow_one] using h
  have ha := (hi 1 (k := 2) (by norm_num)).const_mul (4 : ℝ)
  have hb := (hi 2 (k := 4) (by norm_num)).const_mul (4 : ℝ)
  have hc := (hi 1 (k := 4) (by norm_num)).const_mul (4 : ℝ)
  simp_rw [mul_assoc]
  calc
    _ = (∫ r in Ioi (0 : ℝ), 4*(r^1*Real.exp (-2*r))) -
        (∫ r in Ioi (0 : ℝ), 4*(r^2*Real.exp (-4*r))) -
        (∫ r in Ioi (0 : ℝ), 4*(r^1*Real.exp (-4*r))) := by
      have h := (integral_sub (ha.sub hb) hc).trans
        (congrArg (fun x : ℝ => x - ∫ r in Ioi (0 : ℝ), 4*(r^1*Real.exp (-4*r)))
          (integral_sub ha hb))
      simpa only [Pi.sub_apply, pow_one] using h
    _ = _ := by
      rw [integral_const_mul, integral_const_mul, integral_const_mul,
        hydrogen_radial_moment 1 (by norm_num), hydrogen_radial_moment 2 (by norm_num),
        hydrogen_radial_moment 1 (by norm_num)]
      norm_num

/-- The 1s/2pz transition moment after the angular integration and splitting
the radial quadrant at the diagonal. -/
theorem hydrogen_transition_radial_integral :
    ((∫ r in Ioi (0 : ℝ), r^5*Real.exp (-(3:ℝ)*r))/(3/2) +
      (∫ r in Ioi (0 : ℝ), r^4*Real.exp (-(3:ℝ)*r))/(3/2)^2)/9 = 112/6561 := by
  rw [hydrogen_radial_moment 5 (by norm_num), hydrogen_radial_moment 4 (by norm_num)]
  norm_num

noncomputable def stoAttraction (R : ℝ) : ℝ :=
  1/R - (1 + 1/R) * Real.exp (-2*R)

noncomputable def stoDirect (R : ℝ) : ℝ :=
  1/R - Real.exp (-2*R) * (1/R + 11/8 + 3*R/4 + R^2/6)

/-- Opposite-spin 1s orbitals on the two sites each have occupation 1/2.
The two exchange weights coincide and the intersite exchange vanishes. -/
noncomputable def stoTrialEnergy (R : ℝ) : ℝ :=
  -1/2 - stoAttraction R + (stoDirect R - 5/8)/4

theorem sto_spin_trial_expansion (h Jaa Jab : ℝ) :
    h + (Jaa + Jab)/4 - Jaa/4 - chfWeight (1/2)^2 * Jaa =
      h + (Jab - Jaa)/4 := by
  have hs := occupation_split (1/2 : ℝ) (by constructor <;> norm_num)
  linear_combination -Jaa * hs

theorem sto_trial_formula (R : ℝ) :
    stoTrialEnergy R = -1/2 - 5/32 - 3/(4*R) +
      Real.exp (-2*R) * (21/32 + 3/(4*R) - 3*R/16 - R^2/24) := by
  unfold stoTrialEnergy stoAttraction stoDirect
  ring

theorem sto_trial_strict_upper {R : ℝ} (hR : 4 ≤ R) :
    stoTrialEnergy R < -21/32 - 3/(4*R) := by
  have hp : 0 < R := by linarith
  have hdiv : 3/(4*R) ≤ (3/16 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 4*R)).2
    linarith
  have hsq : 16 ≤ R^2 := by nlinarith [sq_nonneg (R-4)]
  have hcoef : 21/32 + 3/(4*R) - 3*R/16 - R^2/24 < 0 := by linarith
  rw [sto_trial_formula]
  linarith [mul_neg_of_pos_of_neg (Real.exp_pos (-2*R)) hcoef]

theorem pi_lt_twenty_two_sevenths : Real.pi < 22 / 7 :=
  Real.pi_lt_d4.trans (by norm_num)

noncomputable def imsRationalLower (R L : ℝ) : ℝ :=
  -1/2 - 1/(R/2-L) - (22/7)^2/(32*L^2)

theorem ims_rational_lower (R L : ℝ) : imsRationalLower R L ≤ imsLower R L := by
  have hpi : Real.pi^2 ≤ (22/7 : ℝ)^2 := by
    nlinarith [Real.pi_pos, pi_lt_twenty_two_sevenths,
      mul_nonneg (sub_nonneg.mpr pi_lt_twenty_two_sevenths.le)
        (show (0 : ℝ) ≤ 22/7 + Real.pi by positivity)]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hpi (by positivity)) _

private theorem sto_gap_rational {R L gap : ℝ} (hR : 4 ≤ R)
    (hgap : gap ≤ imsRationalLower R L - (-21/32 - 3/(4*R))) :
    gap < imsLower R L - stoTrialEnergy R := by
  linarith [sto_trial_strict_upper hR, ims_rational_lower R L]

theorem sto_ims_gap_20 :
    131708237/7884868320 < imsLower 20 (386/125) - stoTrialEnergy 20 :=
  sto_gap_rational (by norm_num) (by norm_num [imsRationalLower])

theorem sto_ims_gap_24 :
    29633357279/663455575888 < imsLower 24 (707/200) - stoTrialEnergy 24 :=
  sto_gap_rational (by norm_num) (by norm_num [imsRationalLower])

theorem sto_ims_gap_32 :
    107971667674057/1392474320506752 < imsLower 32 (4369/1000) - stoTrialEnergy 32 :=
  sto_gap_rational (by norm_num) (by norm_num [imsRationalLower])

theorem sto_ims_gap_48 :
    211289472720437/1960748946993088 < imsLower 48 (5873/1000) - stoTrialEnergy 48 :=
  sto_gap_rational (by norm_num) (by norm_num [imsRationalLower])

theorem sto_ims_gap_64 :
    12169/100000 < imsLower 64 (904/125) - stoTrialEnergy 64 :=
  sto_gap_rational (by norm_num) (by norm_num [imsRationalLower])

/-- Normalized opposite-spin STO trial data. The Coulomb fields describe the
3D integrals evaluated on the hydrogenic 1s density `exp(-2 r)/π` and
its translate. `oneBody` includes both nuclear attractions. -/
structure HydrogenSTOData (R energy : ℝ) where
  oneBody : ℝ
  sameDirect : ℝ
  crossDirect : ℝ
  hydrogen_energy : oneBody = -1/2 - stoAttraction R
  same_center_integral : sameDirect =
    ∫ r in Ioi (0 : ℝ), (4*r*Real.exp (-2*r) -
      4*r^2*Real.exp (-4*r) - 4*r*Real.exp (-4*r))
  cross_center_integral : crossDirect = stoDirect R
  spin_trial : energy = oneBody + (sameDirect + crossDirect)/4 -
    sameDirect/4 - chfWeight (1/2)^2 * sameDirect

theorem chf_h2plus_continuum_upper_bound_disproof
    {ExactState CHFState : Type*} [Nonempty ExactState] (exactEnergy : ExactState → ℝ)
    (chfEnergy : CHFState → ℝ) (R L : ℝ) (trial : CHFState)
    (lowerBounded : BddBelow (range chfEnergy))
    (ims : ∀ ψ, HydrogenIMSData R L 1 (exactEnergy ψ))
    (sto : HydrogenSTOData R (chfEnergy trial))
    (gap : stoTrialEnergy R < imsLower R L) :
    sInf (range chfEnergy) < sInf (range exactEnergy) := by
  have htrial : chfEnergy trial = stoTrialEnergy R := by
    rw [sto.spin_trial, sto_spin_trial_expansion, sto.hydrogen_energy,
      sto.same_center_integral, hydrogen_1s_direct_radial_integral,
      sto.cross_center_integral, stoTrialEnergy]
  have hlower : imsLower R L ≤ sInf (range exactEnergy) := by
    apply le_csInf (range_nonempty exactEnergy)
    rintro _ ⟨ψ, rfl⟩
    simpa using hydrogen_ims_lower (ims ψ)
  have hupper := csInf_le lowerBounded (mem_range_self trial)
  linarith

theorem chf_h2plus_continuum_at_twenty
    {ExactState CHFState : Type*} [Nonempty ExactState] (exactEnergy : ExactState → ℝ)
    (chfEnergy : CHFState → ℝ) (trial : CHFState)
    (bounded : BddBelow (range chfEnergy))
    (ims : ∀ ψ, HydrogenIMSData 20 (386/125) 1 (exactEnergy ψ))
    (sto : HydrogenSTOData 20 (chfEnergy trial)) :
    sInf (range chfEnergy) < sInf (range exactEnergy) :=
  chf_h2plus_continuum_upper_bound_disproof exactEnergy chfEnergy 20 (386/125)
    trial bounded ims sto (sub_pos.mp ((by norm_num : (0 : ℝ) < 131708237/7884868320).trans
      sto_ims_gap_20))

noncomputable def hydrogenTrial (δ ea eb Jaa Jbb Jab K : ℝ) : ℝ :=
  let a := (1 - δ)/2
  let b := δ/2
  2 * a * ea + 2 * b * eb +
    ((2*a)^2 * Jaa + (2*b)^2 * Jbb + 2*(2*a)*(2*b)*Jab)/2 -
    (a^2 * Jaa + b^2 * Jbb + 2*a*b*K) -
    (chfWeight a^2 * Jaa + chfWeight b^2 * Jbb + 2*chfWeight a*chfWeight b*K)

theorem hydrogen_trial_expansion (δ ea eb Jaa Jbb Jab K : ℝ)
    (hδ : δ ∈ Icc (0 : ℝ) 1) :
    hydrogenTrial δ ea eb Jaa Jbb Jab K = (1-δ)*ea + δ*eb +
      δ*(1-δ)*(Jab-(Jaa+Jbb)/2) -
      2*((1-δ)/2*(δ/2)+chfWeight ((1-δ)/2)*chfWeight (δ/2))*K := by
  have ha := occupation_split ((1-δ)/2) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hb := occupation_split (δ/2) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  unfold hydrogenTrial
  dsimp only
  linear_combination -Jaa * ha - Jbb * hb

private theorem hydrogen_exchange_weight :
    (1/200 : ℝ) ≤
      2 * chfWeight ((1 - 1/10000)/2) * chfWeight ((1/10000)/2) := by
  simp only [chfWeight]
  rw [mul_assoc, ← Real.sqrt_mul (by norm_num)]
  have h : (1/400 : ℝ) ≤ Real.sqrt
      (((1-1/10000)/2 * (1-(1-1/10000)/2)) * ((1/10000)/2 * (1-(1/10000)/2))) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/400)]
    apply Real.sqrt_le_sqrt
    norm_num
  linarith

private theorem hydrogen_trial_upper {ea eb Jaa Jbb Jab K error : ℝ}
    (ha : ea ≤ -1/2 + error) (hb : eb ≤ -1/8 + error)
    (hJ : 2*Jab ≤ Jaa+Jbb) (hK : 1/64 ≤ K) :
    hydrogenTrial (1/10000) ea eb Jaa Jbb Jab K ≤ -1/2 + 3/80000 - 1/12800 + error := by
  rw [hydrogen_trial_expansion _ _ _ _ _ _ _ (by constructor <;> norm_num)]
  have hDirect : (1/10000 : ℝ)*(1-1/10000)*(Jab-(Jaa+Jbb)/2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
  have hWeight : (1/200 : ℝ) ≤
      2 * ((1-1/10000)/2*(1/10000/2)+
        chfWeight ((1-1/10000)/2)*chfWeight (1/10000/2)) := by
    linarith [hydrogen_exchange_weight]
  have hx := mul_le_mul hWeight hK (by norm_num : (0 : ℝ) ≤ 1/64)
    (show 0 ≤ 2 * ((1-1/10000)/2*(1/10000/2)+
      chfWeight ((1-1/10000)/2)*chfWeight (1/10000/2)) by linarith)
  linarith

theorem neutral_hydrogen_trial_strict_upper {ea eb Jaa Jbb Jab K : ℝ}
    (ha : ea = -1/2) (hb : eb = -1/8)
    (hJ : 2*Jab ≤ Jaa+Jbb) (hK : 1/64 ≤ K) :
    hydrogenTrial (1/10000) ea eb Jaa Jbb Jab K < -50004/100000 := by
  have h := hydrogen_trial_upper (ea := ea) (eb := eb) (error := 0)
    (by linarith) (by linarith) hJ hK
  linarith

theorem neutral_hydrogen_exact_ground {State : Type*} (energy : State → ℝ)
    (ground : State) (hg : energy ground = -1/2) (h : ∀ ψ, -1/2 ≤ energy ψ) :
    sInf (range energy) = -1/2 := by
  have hb : BddBelow (range energy) := ⟨-1/2, by rintro _ ⟨ψ, rfl⟩; exact h ψ⟩
  exact le_antisymm (hg ▸ csInf_le hb (mem_range_self ground))
    (le_csInf ⟨energy ground, mem_range_self ground⟩ (by rintro _ ⟨ψ, rfl⟩; exact h ψ))


theorem chf_neutral_hydrogen_upper_bound_disproof
    {State CHFState : Type*} (energy : State → ℝ) (chfEnergy : CHFState → ℝ)
    (ground : State) (hg : energy ground = -1/2) (h : ∀ ψ, -1/2 ≤ energy ψ)
    (trial : CHFState) (bounded : BddBelow (range chfEnergy))
    (Jaa Jbb Jab K : ℝ) (hJ : 2*Jab ≤ Jaa+Jbb) (hK : 1/64 ≤ K)
    (trial_energy : chfEnergy trial = hydrogenTrial (1/10000) (-1/2) (-1/8) Jaa Jbb Jab K) :
    sInf (range chfEnergy) < sInf (range energy) := by
  rw [neutral_hydrogen_exact_ground energy ground hg h]
  apply (csInf_le bounded (mem_range_self trial)).trans_lt
  rw [trial_energy]
  exact (neutral_hydrogen_trial_strict_upper rfl rfl hJ hK).trans (by norm_num)

/-- The two hydrogenic radial survival probabilities outside radius 64. -/
noncomputable def hydrogenTail1s : ℝ := (1+2*64+2*64^2)*Real.exp (-128)
noncomputable def hydrogenTail2p : ℝ :=
  (1+64+64^2/2+64^3/6+64^4/24)*Real.exp (-64)

private noncomputable def radialSurvival : ℕ → ℝ → ℝ
  | 0, r => Real.exp (-r)
  | n+1, r => radialSurvival n r + r^(n+1)*Real.exp (-r)/(n+1).factorial

private theorem radial_survival_derivative (n : ℕ) (r : ℝ) :
    HasDerivAt (radialSurvival n) (-(r^n*Real.exp (-r)/(n.factorial : ℝ))) r := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-r)*(-1)) r :=
    (hasDerivAt_id r).neg.exp
  induction n with
  | zero => simpa [radialSurvival, mul_neg_one] using he
  | succ n hn =>
    have hp : HasDerivAt (fun x : ℝ => x^(n+1)*Real.exp (-x)/(n+1).factorial)
        (((((n+1 : ℕ) : ℝ)*r^n)*Real.exp (-r) +
          r^(n+1)*(Real.exp (-r)*(-1)))/((n+1).factorial : ℝ)) r := by
      simpa only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one] using
        (((hasDerivAt_id r).pow (n+1)).mul he).div_const ((n+1).factorial : ℝ)
    change HasDerivAt (fun x => radialSurvival n x + x^(n+1)*Real.exp (-x)/(n+1).factorial)
      (-(r^(n+1)*Real.exp (-r)/(n+1).factorial)) r
    convert hn.add hp using 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn' : ((n : ℝ)+1) ≠ 0 := by positivity
    field_simp [hf, hn']
    ring

private theorem radial_survival_tendsto (n : ℕ) :
    Filter.Tendsto (radialSurvival n) Filter.atTop (𝓝 0) := by
  induction n with
  | zero => exact Real.tendsto_exp_neg_atTop_nhds_zero
  | succ n ih =>
    simpa only [radialSurvival, zero_div, add_zero] using
      ih.add ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+1)).div_const
        ((n+1).factorial : ℝ))

private theorem radial_survival_integral (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ r in Ioi a, r^n*Real.exp (-r)/(n.factorial : ℝ)) = radialSurvival n a := by
  have h := integral_Ioi_of_hasDerivAt_of_nonpos'
    (g' := fun r => -(r^n*Real.exp (-r)/(n.factorial : ℝ)))
    (fun r _ => radial_survival_derivative n r)
    (fun r hr => neg_nonpos.mpr
      (div_nonneg (mul_nonneg (pow_nonneg (ha.trans hr.out.le) _) (Real.exp_pos _).le)
        (by positivity)))
    (radial_survival_tendsto n)
  rw [integral_neg, zero_sub] at h
  exact neg_injective h

theorem hydrogen_cutoff_1s_radial_integral :
    (∫ r in Ioi (64 : ℝ), 4*r^2*Real.exp (-2*r)) = hydrogenTail1s := by
  calc
    _ = ∫ r in Ioi (64 : ℝ), 2*((2*r)^2*Real.exp (-(2*r))/(2:ℝ)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r => by
        dsimp only
        rw [show -(2*r) = -2*r by ring]
        ring
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi
        (fun r => r^2*Real.exp (-r)/(2 : ℝ)) _ (by norm_num)]
      norm_num
      rw [show (∫ r in Ioi (128 : ℝ), r^2*Real.exp (-r)/2) = radialSurvival 2 128 by
        have h := radial_survival_integral 2 (a := 128) (by norm_num)
        norm_num [Nat.factorial] at h
        exact h]
      norm_num [radialSurvival, hydrogenTail1s, Nat.factorial]
      ring

theorem hydrogen_cutoff_2p_radial_integral :
    (∫ r in Ioi (64 : ℝ), r^4*Real.exp (-r)/24) = hydrogenTail2p := by
  have h := radial_survival_integral 4 (a := 64) (by norm_num)
  norm_num [Nat.factorial] at h
  rw [h]
  norm_num [radialSurvival, hydrogenTail2p, Nat.factorial]
  ring

theorem exp_neg_nat_upper (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (3/8 : ℝ)^n := by
  have he : (8/3 : ℝ) ≤ Real.exp 1 := le_of_lt
    ((show (8/3 : ℝ) < 2.7182818283 by norm_num).trans Real.exp_one_gt_d9)
  have h : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 1)).2
    linarith
  have hn := pow_le_pow_left₀ (Real.exp_pos (-1)).le h n
  simpa [← Real.exp_nat_mul, mul_neg_one] using hn

theorem hydrogen_cutoff_tail_bounds :
    hydrogenTail1s < (1/10^18 : ℝ) ∧ hydrogenTail2p < (1/10^18 : ℝ) := by
  constructor
  · have h : Real.exp (-128) ≤ (3/8 : ℝ)^128 := by simpa using exp_neg_nat_upper 128
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_lt
      (by norm_num [hydrogenTail1s] : (1+2*64+2*64^2)*(3/8 : ℝ)^128 < 1/10^18)
  · have h : Real.exp (-64) ≤ (3/8 : ℝ)^64 := by simpa using exp_neg_nat_upper 64
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_lt
      (by norm_num : (1+64+64^2/2+64^3/6+64^4/24)*(3/8 : ℝ)^64 < 1/10^18)

/-- One cutoff hydrogen eigenfunction. The cutoff is one through radius
64 and linear to zero at 65. `loss` is the removed mass, `cutNorm`
the unnormalized L² norm, and `gradientMass` integrates the cutoff
gradient square against the original density. `distance` is the L²
distance after normalization. The localized expectation uses the weak
eigenfunction identity. -/
structure HydrogenCutoffData (uncutEnergy tail cutEnergy : ℝ) where
  loss : ℝ
  cutNorm : ℝ
  gradientMass : ℝ
  distance : ℝ
  loss_nonneg : 0 ≤ loss
  norm_nonneg : 0 ≤ cutNorm
  norm_sq : cutNorm^2 = 1-loss
  tail_loss : loss ≤ tail
  tail_gradient : gradientMass ≤ tail
  normalized_distance : distance ≤ Real.sqrt tail + (1-cutNorm)
  localized_expectation : cutEnergy = uncutEnergy + gradientMass/(2*cutNorm^2)

theorem hydrogen_cutoff_errors {uncutEnergy tail cutEnergy : ℝ}
    (h : tail < 1/10^18) (D : HydrogenCutoffData uncutEnergy tail cutEnergy) :
    cutEnergy ≤ uncutEnergy + 1/10^18 ∧ D.distance ≤ 2/10^9 := by
  have hnorm : 1/2 < D.cutNorm^2 := by linarith [D.norm_sq, D.tail_loss]
  have hnorm' : D.cutNorm ≤ 1 := by
    nlinarith [D.norm_sq, D.loss_nonneg, sq_nonneg (D.cutNorm - 1)]
  have hdiff : 1-D.cutNorm ≤ D.loss := by
    nlinarith [D.norm_sq, mul_nonneg D.norm_nonneg (sub_nonneg.mpr hnorm')]
  have hs : Real.sqrt tail ≤ 1/10^9 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  have hgrad : D.gradientMass/(2*D.cutNorm^2) ≤ (1/10^18 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [D.tail_gradient]
  exact ⟨by linarith [D.localized_expectation], by linarith [D.normalized_distance, D.tail_loss]⟩

/-- Tensor-form exchange integral `K = ⟪a ⊗ a,W(b ⊗ b)⟫`.
The terms split the cutoff change by changing one tensor at a time.
The factor four in each estimate comes from normalized tensor factors
and the translated-Hardy bound of two on the Coulomb-multiplied tensor. -/
structure HydrogenTransitionData (aDistance bDistance cutExchange : ℝ) where
  uncutExchange : ℝ
  changeA : ℝ
  changeB : ℝ
  integral_1s_2pz : uncutExchange =
    ((∫ r in Ioi (0 : ℝ), r^5*Real.exp (-(3:ℝ)*r))/(3/2) +
      (∫ r in Ioi (0 : ℝ), r^4*Real.exp (-(3:ℝ)*r))/(3/2)^2)/9
  tensor_change : cutExchange - uncutExchange = changeA + changeB
  hardy_a : |changeA| ≤ 4*aDistance
  hardy_b : |changeB| ≤ 4*bDistance

theorem hydrogen_coupling_gt_one_sixty_fourth : (1/64 : ℝ) < 112/6561 := by norm_num

theorem hydrogen_cutoff_exchange_lower {a b K : ℝ}
    (ha : a ≤ 2/10^9) (hb : b ≤ 2/10^9) (D : HydrogenTransitionData a b K) :
    1/64 ≤ K := by
  have hA := neg_le_of_abs_le D.hardy_a
  have hB := neg_le_of_abs_le D.hardy_b
  linarith [D.integral_1s_2pz.trans hydrogen_transition_radial_integral, D.tensor_change]

/-- Scalar integrals for the two cutoff orbitals on a single site. The
radial cutoff preserves the angular orthogonality of 1s and 2pz. The
direct-form comparison is positivity on the difference of their densities. -/
structure CutoffHydrogenSite where
  energy1s : ℝ
  energy2p : ℝ
  Jaa : ℝ
  Jbb : ℝ
  Jab : ℝ
  K : ℝ
  cutoff1s : HydrogenCutoffData (-1/2) hydrogenTail1s energy1s
  cutoff2p : HydrogenCutoffData (-1/8) hydrogenTail2p energy2p
  transition : HydrogenTransitionData cutoff1s.distance cutoff2p.distance K
  direct_positive : 2*Jab ≤ Jaa+Jbb

noncomputable def cutoffSiteTrialEnergy (D : CutoffHydrogenSite) : ℝ :=
  hydrogenTrial (1/10000) D.energy1s D.energy2p D.Jaa D.Jbb D.Jab D.K

theorem cutoff_hydrogen_site_upper (D : CutoffHydrogenSite) :
    cutoffSiteTrialEnergy D ≤ -500040624999999999/1000000000000000000 := by
  obtain ⟨h₁, h₂⟩ := hydrogen_cutoff_tail_bounds
  obtain ⟨ha, hda⟩ := hydrogen_cutoff_errors h₁ D.cutoff1s
  obtain ⟨hb, hdb⟩ := hydrogen_cutoff_errors h₂ D.cutoff2p
  unfold cutoffSiteTrialEnergy
  linarith [hydrogen_trial_upper ha hb D.direct_positive
    (hydrogen_cutoff_exchange_lower hda hdb D.transition)]

/-- Orbitals supported within radius 65 of centers at separation 200000
have intersite Coulomb kernel bounded by the reciprocal separation of
their supports. -/
theorem neutral_h2_intersite_kernel {X : Type*} [PseudoMetricSpace X]
    {a b x y : X} (hab : dist a b = 200000)
    (ha : dist a x ≤ 65) (hb : dist y b ≤ 65) :
    1/dist x y ≤ 1/(200000-2*65) := by
  have hxy : 200000-2*65 ≤ dist x y := by
    linarith [dist_triangle a x b, dist_triangle x y b]
  exact one_div_le_one_div_of_le (by norm_num) hxy

/-- Localized trial with one electron of total occupation per center.
`crossDirect` is the intersite direct repulsion between the two unit-mass
densities and `remoteAttraction` the cross nuclear energy. Cross exchange
vanishes because the site supports are disjoint. -/
structure NeutralH2TrialData (energy : ℝ) where
  left : CutoffHydrogenSite
  right : CutoffHydrogenSite
  crossDirect : ℝ
  remoteAttraction : ℝ
  cross_bound : crossDirect ≤ 1/(200000-2*65)
  remote_nonpos : remoteAttraction ≤ 0
  trial_form : energy = cutoffSiteTrialEnergy left + cutoffSiteTrialEnergy right +
    crossDirect + remoteAttraction

theorem chf_neutral_h2_continuum_upper_bound_disproof
    {ExactState CHFState : Type*} [Nonempty ExactState] (exactEnergy : ExactState → ℝ)
    (chfEnergy : CHFState → ℝ) (trial : CHFState)
    (lowerBounded : BddBelow (range chfEnergy))
    (ims : ∀ ψ, HydrogenIMSData 200000 50000 2 (exactEnergy ψ))
    (trialData : NeutralH2TrialData (chfEnergy trial)) :
    17749240953649020637/489681500000000000000000 ≤
      sInf (range exactEnergy) - sInf (range chfEnergy) := by
  have hlower : 2*imsLower 200000 50000 ≤ sInf (range exactEnergy) := by
    apply le_csInf (range_nonempty exactEnergy)
    rintro _ ⟨ψ, rfl⟩
    exact hydrogen_ims_lower (ims ψ)
  have hu := csInf_le lowerBounded (mem_range_self trial)
  have h₁ := cutoff_hydrogen_site_upper trialData.left
  have h₂ := cutoff_hydrogen_site_upper trialData.right
  have h₃ := trialData.cross_bound
  have h₄ := ims_rational_lower 200000 50000
  norm_num [imsRationalLower] at h₃ h₄
  linarith [trialData.trial_form, trialData.remote_nonpos]

theorem neutral_h2_gap_positive :
    (0 : ℝ) < 17749240953649020637/489681500000000000000000 := by norm_num

end CHFContinuumDisproof
