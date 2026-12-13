import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Large-charge CHF and power functional thresholds

The two-electron continuum form inputs are stated as data on normalized form
domains. The rounding, rescaling, two-determinant minimization and charge
certificates are proved for those inputs.

The power-functional violation theorems concern fixed `α ∈ (1/2, 1]`.
`power_functional_sharp_threshold_general` covers `1/2 < α < 1`,
with explicit cutoffs in `power_functional_alpha_three_quarters`,
`power_functional_alpha_two_thirds`, and `power_functional_alpha_three_fifths`.
`power_functional_alpha_one` covers `α = 1`.

At `α = 1/2`, the physical lower bound `E_M(2, Z) ≤ E_0(2, Z)` follows
from Frank–Lieb–Seiringer–Siedentop (2007, Proposition 12, arXiv:0705.1587).
The model encodes projector idempotence `power (1/2) (embed d) = hf d`,
boundedness below, and pointwise monotonicity on `[1/2, 1]`. These inputs
give `EPower (1/2) ≤ EPower α ≤ EHF` throughout that interval.
-/

namespace PowerFunctionalSharpThreshold

open Set
open scoped BigOperators

noncomputable def powerConstant (α : ℝ) : ℝ :=
  5 * (1 - α) * (80 * α) ^ (α / (1 - α))

noncomputable def powerExponent (α : ℝ) : ℝ := (2*α - 1)/(1 - α)

theorem power_young_minimum {α t ε : ℝ} (ha : 0 < α) (ha₁ : α < 1)
    (ht : 0 < t) (he : 0 ≤ ε) :
    ε / 16 - 5*t*ε^α ≥ -powerConstant α * t^(1/(1-α)) := by
  let a : ℝ := 80 * α * t
  let m : ℝ := a ^ (1/(1-α))
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have h₁ : 0 < 1 - α := by linarith
  have hm : 0 < m := Real.rpow_pos_of_pos ha₀ _
  have hm₀ : m ^ (1-α) = a := by
    dsimp only [m]
    rw [← Real.rpow_mul ha₀.le, one_div_mul_cancel (ne_of_gt h₁), Real.rpow_one]
  have h := Real.geom_mean_le_arith_mean2_weighted ha.le h₁.le he hm.le
    (show α + (1-α) = 1 by ring)
  rw [hm₀] at h
  have hsplit : (1/(1-α) : ℝ) = 1 + α/(1-α) := by
    field_simp [ne_of_gt h₁]
    ring
  have hbase : (80*α)^(1/(1-α)) = (80*α)*(80*α)^(α/(1-α)) := by
    calc
      _ = (80*α)^(1 + α/(1-α)) := congrArg (fun x : ℝ => (80*α)^x) hsplit
      _ = _ := by rw [Real.rpow_add (by positivity : 0 < 80*α), Real.rpow_one]
  have hmC : (1-α) * m = 16 * α * (powerConstant α * t^(1/(1-α))) := by
    dsimp only [m, a]
    rw [Real.mul_rpow (by positivity : 0 ≤ 80*α) ht.le, hbase]
    unfold powerConstant
    ring
  rw [hmC] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 16*α by positivity)).mp
  dsimp only [a] at h
  linarith only [h]

theorem power_young_scaled {α Z ε : ℝ} (ha : 1/2 < α) (ha₁ : α < 1)
    (hZ : 0 < Z) (he : 0 ≤ ε) :
    Z^2 * (ε/16 - 5*(1/Z)*ε^α) ≥ -powerConstant α * Z^(-powerExponent α) := by
  have h := mul_le_mul_of_nonneg_left
    (power_young_minimum (by linarith : 0 < α) ha₁ (one_div_pos.mpr hZ) he)
    (sq_nonneg Z)
  have hexp : (2 : ℝ) + -(1/(1-α)) = -powerExponent α := by
    unfold powerExponent
    field_simp [ne_of_gt (sub_pos.mpr ha₁)]
    ring
  have hs : Z^2 * (1/Z)^(1/(1-α)) = Z^(-powerExponent α) := by
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast Z 2,
      ← Real.rpow_add hZ]
    exact congrArg (fun x : ℝ => Z^x) (by exact_mod_cast hexp)
  calc
    -powerConstant α * Z^(-powerExponent α) =
        Z^2 * (-powerConstant α * (1/Z)^(1/(1-α))) := by rw [← hs]; ring
    _ ≤ _ := h

private theorem inverse_charge {Z : ℝ} (hZ : 256 ≤ Z) :
    0 < 1/Z ∧ 1/Z ≤ 1/256 := by
  have hp : 0 < Z := by linarith
  exact ⟨one_div_pos.mpr hp, one_div_le_one_div_of_le (by norm_num) hZ⟩

theorem chf_rounding_strict {Z u : ℝ} (hZ : 256 ≤ Z) (hu : 0 < u) :
    0 < u * (1/2 - 71/Z) := by
  have h := (inverse_charge hZ).2
  rw [show 71/Z = 71*(1/Z) by ring]
  exact mul_pos hu (by linarith)

theorem chf_rounding_nonneg {Z u : ℝ} (hZ : 256 ≤ Z) (hu : 0 ≤ u) :
    0 ≤ u * (1/2 - 71/Z) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  · exact (chf_rounding_strict hZ hu).le

theorem low_energy_excess {t δ : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/256)
    (hδ : 0 ≤ δ) (h : δ ≤ t * (5/8 + Real.sqrt (8*δ+8))) : δ ≤ 4*t := by
  have hs : Real.sqrt (8*δ+8) ≤ δ + 3 := by
    rw [← Real.sqrt_sq (show 0 ≤ δ+3 by linarith)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (δ-1)]
  have h₁ : δ ≤ t * (29/8+δ) := h.trans
    (mul_le_mul_of_nonneg_left (by linarith) ht)
  have h₂ := mul_le_mul_of_nonneg_right ht' hδ
  linarith

/-- Finite spectral-tail estimate: `n` are the commuting tail occupations,
`ε` their trace bound and `k` the kinetic diagonal in the same basis.
Choosing `k = 1` gives the Hilbert–Schmidt estimate. -/
theorem tail_power_trace {ι : Type*} [Fintype ι] (n k : ι → ℝ)
    {ε p : ℝ} (hp : 1 < p) (hn : ∀ i, 0 ≤ n i) (hk : ∀ i, 0 ≤ k i)
    (hε : ∀ i, n i ≤ ε) :
    (∑ i, n i ^ p * k i) ≤ ε ^ (p - 1) * ∑ i, n i * k i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := Real.rpow_le_rpow (hn i) (hε i) (by linarith : 0 ≤ p-1)
  have hpow : n i ^ p = n i * n i ^ (p-1) := by
    rcases (hn i).eq_or_lt with hi | hi
    · have hz : n i = 0 := hi.symm
      simp [hz, Real.zero_rpow (ne_of_gt (show 0 < p by linarith))]
    · calc
        _ = n i ^ (1 + (p-1)) := congrArg (fun x : ℝ => n i ^ x) (by ring)
        _ = _ := by rw [Real.rpow_add hi, Real.rpow_one]
  rw [hpow, ← mul_assoc, mul_comm (ε ^ (p-1))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hn i)) (hk i)

/-- Finite-rank Ky Fan estimate for a rank-two projection. The given
numbers are its diagonal in the natural-orbital basis. The trace
condition equates the off-head projection mass to the head holes. -/
theorem leading_two_trace_bound {ι : Type*} [Fintype ι]
    (head pHead : Fin 2 → ℝ) (tail pTail : ι → ℝ) (cutoff : ℝ)
    (head_order : ∀ i, cutoff ≤ head i) (tail_order : ∀ i, tail i ≤ cutoff)
    (head_probability : ∀ i, pHead i ≤ 1) (tail_probability : ∀ i, 0 ≤ pTail i)
    (trace_balance : (∑ i, (1-pHead i)) = ∑ i, pTail i) :
    (∑ i, head i*pHead i) + (∑ i, tail i*pTail i) ≤ ∑ i, head i := by
  have hl : cutoff * ∑ i, (1-pHead i) ≤ ∑ i, head i*(1-pHead i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (head_order i) (sub_nonneg.mpr (head_probability i))
  have hr : (∑ i, tail i*pTail i) ≤ cutoff * ∑ i, pTail i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (tail_order i) (tail_probability i)
  rw [trace_balance] at hl
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib] at hl
  linarith

/-- On the head use the holes and on the tail use the original occupations
to control the CHF correction in both trace and kinetic trace. -/
theorem chf_correction_trace_weights {ι : Type*} [Fintype ι] (n k : ι → ℝ)
    (hn : ∀ i, n i ∈ Icc (0 : ℝ) 1) (hk : ∀ i, 0 ≤ k i) :
    (∑ i, k i*(n i*(1-n i))) ≤ ∑ i, k i*n i ∧
    (∑ i, k i*(n i*(1-n i))) ≤ ∑ i, k i*(1-n i) := by
  constructor
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hk i)
    exact mul_le_of_le_one_right (hn i).1 (by linarith [(hn i).1])
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hk i)
    exact mul_le_of_le_one_left (sub_nonneg.mpr (hn i).2) (hn i).2

/-- Scalar traces from natural-orbital rounding. `δ = Tr(Gγ)`, `δR = Tr(GR)`,
`ε = Tr(B₀)`, and `u = Tr(G B₀)`, where `G = h₁ + 1/2`.
`leak` bounds the squared projection from the natural tail to the hydrogenic
1s subspace. `kineticR = Tr(TR)` and `potentialR` is the supremum of the
rounded density's Coulomb potential. The hydrogen gap and the kinetic
form inequality enter through their scalar compressions. -/
structure NaturalOrbitalData (t : ℝ) where
  δ : ℝ
  δR : ℝ
  ε : ℝ
  u : ℝ
  leak : ℝ
  kineticR : ℝ
  potentialR : ℝ
  fullKinetic : ℝ
  fullDirect : ℝ
  fullExchange : ℝ
  fullEnergy : ℝ
  nonneg : 0 ≤ δ ∧ 0 ≤ δR ∧ 0 ≤ ε ∧ 0 ≤ u ∧ 0 ≤ kineticR
  direct_full_nonneg : 0 ≤ fullDirect
  energy_full : fullEnergy = -1 + δ + t*(fullDirect-fullExchange)
  below_bare : fullEnergy ≤ -1+5*t/8
  kinetic_full : fullKinetic ≤ 4*δ+4
  hardy_full : fullExchange ≤ Real.sqrt (2*fullKinetic)
  ky_fan : (3/8)*ε ≤ δ
  head_occupation : (1-ε)*δR ≤ δ
  leakage : (3/8)*leak ≤ δR
  tail_spectrum : (3/8)*(1-leak)*ε ≤ u
  kinetic : kineticR ≤ 4*δR+4
  hardy_potential : potentialR ≤ 2*Real.sqrt (2*kineticR)

private theorem rounding_trace_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/256)
    (D : NaturalOrbitalData t) :
    D.ε ≤ 1/5 ∧ D.δR ≤ 5*t ∧ D.ε ≤ 4*D.u ∧ D.kineticR ≤ 5 ∧ D.potentialR ≤ 7 := by
  have hX : D.fullExchange ≤ Real.sqrt (8*D.δ+8) :=
    D.hardy_full.trans (Real.sqrt_le_sqrt (by linarith [D.kinetic_full]))
  have hd := mul_nonneg ht D.direct_full_nonneg
  have hh := mul_le_mul_of_nonneg_left hX ht
  have hδ := low_energy_excess ht ht' D.nonneg.1
    (by linarith [D.energy_full, D.below_bare])
  have hε : D.ε ≤ 1/5 := by linarith [D.ky_fan]
  have hR : D.δR ≤ 5*t := by
    nlinarith [D.head_occupation, mul_nonneg (show 0 ≤ 1/5-D.ε by linarith) D.nonneg.2.1]
  have hu : D.ε ≤ 4*D.u := by
    have hgap : 1/4 ≤ (3/8 : ℝ)*(1-D.leak) := by linarith [D.leakage]
    have htail := mul_le_mul_of_nonneg_right hgap D.nonneg.2.2.1
    linarith [D.tail_spectrum]
  have hk : D.kineticR ≤ 5 := by linarith [D.kinetic]
  have hp : Real.sqrt (2*D.kineticR) ≤ 7/2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7/2)]
    exact Real.sqrt_le_sqrt (by linarith)
  exact ⟨hε, hR, hu, hk, by linarith [D.hardy_potential]⟩

/-- Differences from the determinant which fills the two leading natural
orbitals. The direct-energy term uses the positive Coulomb form on the
density difference. The one-body term uses the kinetic energy of the tail
minus the cost of the holes in the leading orbitals. -/
structure RoundedEnergyData {t : ℝ} (D : NaturalOrbitalData t) (candidate rounded : ℝ) where
  oneBodyChange : ℝ
  directChange : ℝ
  exchangeChange : ℝ
  one_body : D.u - D.δR*D.ε ≤ oneBodyChange
  direct : -D.potentialR*D.ε ≤ directChange
  input_energy : candidate = D.fullEnergy
  energy : candidate - rounded = oneBodyChange + t*(directChange-exchangeChange)

private theorem rounded_energy_change {t candidate rounded exchange : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1/256) {D : NaturalOrbitalData t} (E : RoundedEnergyData D candidate rounded)
    (hx : E.exchangeChange ≤ exchange) :
    D.u/2 - t*(7*D.ε + exchange) ≤ candidate - rounded := by
  obtain ⟨_, hR, hu, _, hP⟩ := rounding_trace_bounds ht ht' D
  have h₁ := mul_le_mul_of_nonneg_right (show D.δR ≤ 1/8 by linarith) D.nonneg.2.2.1
  have h₂ := mul_le_mul_of_nonneg_right hP D.nonneg.2.2.1
  have h₃ : -(7*D.ε + exchange) ≤ E.directChange - E.exchangeChange := by
    linarith [E.direct]
  linarith [E.one_body, E.energy, mul_le_mul_of_nonneg_left h₃ ht]

/-- A translated-Hardy/Cauchy–Schwarz estimate on an exchange block.
`hsSq` is its squared Hilbert–Schmidt norm and `gradSq` the squared
Hilbert–Schmidt norm after differentiating the first spatial variable. -/
structure HardyExchangeData (exchange hsSq gradSq : ℝ) : Prop where
  hs_nonneg : 0 ≤ hsSq
  grad_nonneg : 0 ≤ gradSq
  exchange_le : exchange ≤ Real.sqrt (hsSq*gradSq)

/-- Spectral and Hardy data for the natural tail `B₀^α`. The cross term is
twice the exchange bilinear form of the head projection and the tail.
The gradient estimate comes from the kinetic diagonal in the natural basis
and `G ≥ T/4 - 1/2`. -/
structure NaturalPowerExchangeData {t : ℝ} (D : NaturalOrbitalData t)
    (exchangeChange α : ℝ) where
  cross : ℝ
  tail : ℝ
  hsSq : ℝ
  gradSq : ℝ
  exchange_order : exchangeChange ≤ cross + tail
  cross_hardy : cross ≤ 2 * Real.sqrt D.kineticR * Real.sqrt hsSq
  hs_spectral : hsSq ≤ D.ε^(2*α)
  grad_spectral : gradSq ≤ D.ε^(2*α-1)*(4*D.u+2*D.ε)
  hardy : HardyExchangeData tail hsSq gradSq

private theorem power_exchange_bounds {t exchangeChange α : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/256) (ha : 1/2 ≤ α) {D : NaturalOrbitalData t}
    (X : NaturalPowerExchangeData D exchangeChange α) :
    X.cross ≤ 5*D.ε^α ∧ X.tail ≤ 7*D.u := by
  obtain ⟨he, _, hu, hT, _⟩ := rounding_trace_bounds ht ht' D
  have hε : 0 ≤ D.ε := D.nonneg.2.2.1
  have hup : 0 ≤ D.u := D.nonneg.2.2.2.1
  have hα : 0 ≤ α := by linarith
  have hs : Real.sqrt X.hsSq ≤ D.ε^α := by
    apply (Real.sqrt_le_iff).2
    refine ⟨Real.rpow_nonneg hε _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε]
    have hexp : α*((2 : ℕ) : ℝ) = 2*α := by push_cast; ring
    rw [hexp]
    exact X.hs_spectral
  have hk : Real.sqrt D.kineticR ≤ 5/2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5/2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcu := mul_le_mul hk hs (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 5/2)
  have hhs : X.hsSq ≤ D.ε := X.hs_spectral.trans
    (Real.rpow_le_self_of_le_one hε (by linarith) (by linarith))
  have hg : X.gradSq ≤ 4*D.u + 2*D.ε := X.grad_spectral.trans
    (mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one hε (by linarith) (by linarith)))
  have hprod : X.hsSq * X.gradSq ≤ (7*D.u)^2 := by
    have h₁ : X.hsSq ≤ 4*D.u := hhs.trans hu
    have h₂ : X.gradSq ≤ 12*D.u := by linarith
    have h := mul_le_mul h₁ h₂ X.hardy.grad_nonneg (by positivity : 0 ≤ 4*D.u)
    nlinarith [sq_nonneg D.u]
  exact ⟨by linarith [X.cross_hardy],
    X.hardy.exchange_le.trans ((Real.sqrt_le_iff).2 ⟨by positivity, hprod⟩)⟩

theorem power_natural_orbital_rounding {t candidate rounded α : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/256) (ha : 1/2 ≤ α) {D : NaturalOrbitalData t}
    {E : RoundedEnergyData D candidate rounded} (X : NaturalPowerExchangeData D E.exchangeChange α) :
    D.ε/16 - 5*t*D.ε^α ≤ candidate - rounded := by
  obtain ⟨_, _, he, _, _⟩ := rounding_trace_bounds ht ht' D
  obtain ⟨hc, hk⟩ := power_exchange_bounds ht ht' ha X
  have h := rounded_energy_change ht ht' E
    (show E.exchangeChange ≤ 5*D.ε^α + 7*D.u by linarith [X.exchange_order])
  have hu := D.nonneg.2.2.2.1
  have htu := mul_le_mul_of_nonneg_right ht' hu
  have htte := mul_le_mul_of_nonneg_left he ht
  linarith

/-- The CHF correction uses the occupation factors `sqrt(n*(1-n))`.
For the head, its HS square is bounded by the trace of the holes. For the
tail, it is bounded by the tail trace. The gradient bound includes both
head and tail kinetic traces. `ordinaryExchange` describes the uncorrected
exchange change. -/
structure NaturalCHFExchangeData {t candidate rounded : ℝ} {D : NaturalOrbitalData t}
    (E : RoundedEnergyData D candidate rounded) where
  ordinaryExchange : ℝ
  ordinaryPower : NaturalPowerExchangeData D ordinaryExchange 1
  correction : ℝ
  hsSq : ℝ
  gradSq : ℝ
  exchange_split : E.exchangeChange ≤ ordinaryExchange + correction
  correction_hs : hsSq ≤ 2*D.ε
  correction_gradient : gradSq ≤ D.kineticR*D.ε + 4*D.u + 2*D.ε
  hardy : HardyExchangeData correction hsSq gradSq

theorem chf_natural_orbital_rounding {Z candidate rounded : ℝ} (hZ : 256 ≤ Z)
    {D : NaturalOrbitalData (1/Z)} {E : RoundedEnergyData D candidate rounded}
    (X : NaturalCHFExchangeData E) :
    D.u * (1/2 - 71/Z) ≤ candidate - rounded := by
  obtain ⟨ht, ht'⟩ := inverse_charge hZ
  obtain ⟨_, _, he, hk, _⟩ := rounding_trace_bounds ht.le ht' D
  obtain ⟨hc, hx⟩ := power_exchange_bounds ht.le ht' (by norm_num : (1/2 : ℝ) ≤ 1)
    X.ordinaryPower
  rw [Real.rpow_one] at hc
  have hT := mul_le_mul_of_nonneg_right hk D.nonneg.2.2.1
  have h₁ : X.hsSq ≤ 8*D.u := by linarith [X.correction_hs]
  have h₂ : X.gradSq ≤ 32*D.u := by linarith [X.correction_gradient]
  have hu : 0 ≤ D.u := D.nonneg.2.2.2.1
  have hprod : X.hsSq*X.gradSq ≤ (16*D.u)^2 := by
    have h := mul_le_mul h₁ h₂ X.hardy.grad_nonneg (by positivity : 0 ≤ 8*D.u)
    nlinarith only [h]
  have hcorr := X.hardy.exchange_le.trans
    ((Real.sqrt_le_iff).2 ⟨(show 0 ≤ 16*D.u by positivity), hprod⟩)
  have h := rounded_energy_change ht.le ht' E
    (show E.exchangeChange ≤ 5*D.ε + 23*D.u by
      linarith [X.exchange_split, X.ordinaryPower.exchange_order])
  have hte := mul_le_mul_of_nonneg_left he ht.le
  calc
    D.u * (1/2 - 71/Z) = D.u/2 - (1/Z)*(71*D.u) := by ring
    _ ≤ candidate - rounded := by linarith

noncomputable def pairCoupling : ℝ := 112/6561
noncomputable def pairDrop : ℝ := pairCoupling^2/24

theorem pair_coupling_radial_formula :
    ((120 / ((3/2)*(3:ℝ)^6) + 24 / ((3/2)^2*(3:ℝ)^5))/9) = pairCoupling := by
  norm_num [pairCoupling]

theorem pair_drop_exact : pairDrop = 1568/129140163 := by norm_num [pairDrop, pairCoupling]

theorem rayleigh_quotient_drop {t d coupling gap : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hs : t*d/6 ≤ 1)
    (hc : t*d/2 ≤ coupling) (hg : gap ≤ 3) :
    ((t*d/6)^2 * gap - 2*(t*d/6)*coupling)/(1 + (t*d/6)^2) ≤ -(t*d)^2/24 := by
  have ha : 0 ≤ t*d/6 := by positivity
  have hsq : (t*d/6)^2 ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hs)]
  apply (div_le_iff₀ (by positivity)).2
  have h₁ := mul_le_mul_of_nonneg_left hg (sq_nonneg (t*d/6))
  have h₂ := mul_le_mul_of_nonneg_left hc ha
  have h₃ := mul_le_mul_of_nonneg_left hsq (sq_nonneg (t*d))
  nlinarith only [h₁, h₂, h₃]

theorem hf_square_completion {e t : ℝ} (he : 0 ≤ e) :
    -10000 * t^4 ≤ e/8 - 2 * Real.sqrt 2 * 25 * t^2 * Real.sqrt e := by
  have h := sq_nonneg (Real.sqrt e - 200*Real.sqrt 2*t^2)
  nlinarith only [h, Real.sq_sqrt he, congrArg (fun x : ℝ => 40000*x*t^4)
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]

/-- The radial 1s singles response satisfies the upper derivative bound
used in the coherent reference. The first two exponential series terms
already imply the required rational inequality. -/
theorem radial_response_slope_upper {r : ℝ} (hr : 0 < r) :
    5/8-3/(8*r)-3/(16*r^2) +
      Real.exp (-2*r)*(1/2+3/(4*r)+3/(16*r^2)) ≤ 5/8 := by
  have h := Real.add_one_le_exp (2*r)
  have hpoly : 8*r^2+12*r+3 ≤ Real.exp (2*r)*(6*r+3) := by
    have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ 6*r+3 by positivity)
    nlinarith only [hm, sq_nonneg r]
  have hmul := mul_le_mul_of_nonneg_left hpoly (Real.exp_pos (-2*r)).le
  have hn : Real.exp (-2*r)*Real.exp (2*r) = 1 := by
    rw [← Real.exp_add, show -2*r+2*r = 0 by ring, Real.exp_zero]
  rw [← mul_assoc, hn, one_mul] at hmul
  have hpos : 0 < 16*r^2 := by positivity
  apply (mul_le_mul_iff_right₀ hpos).1
  set e := Real.exp (-2*r)
  field_simp [hr.ne']
  nlinarith only [hmul]

/-- Fock expansion about the coherent closed-shell reference.
`e = Tr(Qφ R)`, `kinetic = Tr(T Qφ R Qφ)`. `diagonal` is the
trace of the Fock form on the two diagonal blocks after cancelling
the occupied energy via the trace constraint. `offDiagonal` is the
cross trace, estimated by the occupied Fock residual. -/
structure FockReferenceData (t candidate reference : ℝ) where
  e : ℝ
  kinetic : ℝ
  diagonal : ℝ
  offDiagonal : ℝ
  direct : ℝ
  exchange : ℝ
  residualHS : ℝ
  crossHS : ℝ
  occupiedEnergy : ℝ
  overlapSq : ℝ
  potentialDifference : ℝ
  responseNorm : ℝ
  responsePotential : ℝ
  nonneg : 0 ≤ e ∧ 0 ≤ kinetic ∧ 0 ≤ direct ∧ 0 ≤ residualHS ∧ 0 ≤ crossHS
  occupied_energy : occupiedEnergy ≤ -49/100
  overlap_bound : overlapSq ≤ (4*t)^2
  spectral_form : (-1/2+(3/8)*(1-overlapSq)-occupiedEnergy)*e ≤ diagonal
  kinetic_form : kinetic/4-(1+occupiedEnergy)*e ≤ diagonal
  potential_difference : potentialDifference ≤ 17*t
  response_norm : responseNorm ≤ 2
  response_potential : 0 ≤ responsePotential ∧ responsePotential ≤ 4
  occupied_residual : residualHS ≤
    Real.sqrt 2*(t*potentialDifference+t^2*responseNorm*responsePotential)
  cross_bound : crossHS ≤ Real.sqrt e
  off_diagonal_bound : -(2*residualHS*crossHS) ≤ offDiagonal
  exchange_hardy : HardyExchangeData exchange (2*e) (2*kinetic+4*e)
  expansion : candidate - reference = diagonal + offDiagonal + t*(direct - exchange)

theorem hf_reference_lower_scaled {t candidate reference : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/256) (D : FockReferenceData t candidate reference) :
    reference - 10000*t^4 ≤ candidate := by
  have ht₂ : t^2 ≤ (1/256 : ℝ)^2 := pow_le_pow_left₀ ht ht' 2
  have hcoef : (1/3 : ℝ) ≤ -1/2+(3/8)*(1-D.overlapSq)-D.occupiedEnergy := by
    nlinarith only [ht₂, D.overlap_bound, D.occupied_energy]
  have hhydrogen : D.e/3 ≤ D.diagonal := by
    have h := (mul_le_mul_of_nonneg_right hcoef D.nonneg.1).trans D.spectral_form
    linarith only [h]
  have hkinetic : D.kinetic/4-D.e ≤ D.diagonal := by
    have h := mul_le_mul_of_nonneg_right
      (show 1+D.occupiedEnergy ≤ 1 by linarith [D.occupied_energy]) D.nonneg.1
    linarith [D.kinetic_form]
  have hgap : D.e/6+D.kinetic/32 ≤ D.diagonal := by
    linarith [hhydrogen, hkinetic]
  have hPotential := mul_le_mul_of_nonneg_left D.potential_difference ht
  have hResponse := mul_le_mul D.response_norm D.response_potential.2 D.response_potential.1
    (by norm_num : (0 : ℝ) ≤ 2)
  have hResponse' := mul_le_mul_of_nonneg_left hResponse (sq_nonneg t)
  have hresidual := D.occupied_residual.trans (mul_le_mul_of_nonneg_left
    (show t*D.potentialDifference+t^2*D.responseNorm*D.responsePotential ≤ 25*t^2 by
      linarith only [hPotential, hResponse'])
    (Real.sqrt_nonneg 2))
  have hres := mul_le_mul
    (show D.residualHS ≤ Real.sqrt 2*25*t^2 by linarith only [hresidual])
    D.cross_bound D.nonneg.2.2.2.2 (show 0 ≤ Real.sqrt 2*25*t^2 by positivity)
  have hoff : -(2*Real.sqrt 2*25*t^2*Real.sqrt D.e) ≤ D.offDiagonal := by
    linarith [D.off_diagonal_bound]
  have hX' : D.exchange ≤ D.kinetic + 4*D.e := by
    apply D.exchange_hardy.exchange_le.trans
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith [D.nonneg.1, D.nonneg.2.1], by nlinarith [sq_nonneg D.kinetic]⟩
  have hX : -(D.kinetic + 4*D.e) ≤ D.direct - D.exchange := by
    linarith [D.nonneg.2.2.1]
  have h := mul_le_mul_of_nonneg_left hX ht
  have he := mul_le_mul_of_nonneg_right ht' D.nonneg.1
  have hk := mul_le_mul_of_nonneg_right ht' D.nonneg.2.1
  have hdiff : D.e/8 - 2*Real.sqrt 2*25*t^2*Real.sqrt D.e ≤ candidate-reference := by
    linarith [D.expansion, D.nonneg.1, D.nonneg.2.1]
  linarith [hf_square_completion (t := t) D.nonneg.1]

/-- Matrix entries in the orthonormal span of the coherent 1s and bare
2pz closed-shell determinants. The one-body off-diagonal entry vanishes.
`coulomb` is the off-diagonal Coulomb form, and the Hardy bound
`‖W V‖ ≤ 1` combines with `‖Uφ - Ua‖ ≤ 8t`
to give its perturbation estimate. -/
structure TwoDeterminantData (t : ℝ) {State : Type*}
    (energy : State → ℝ) (reference : ℝ) where
  mixing : ℝ → State
  coulomb : ℝ
  secondDiagonal : ℝ
  determinantDistance : ℝ
  orbitalDistance : ℝ
  coulombNorm : ℝ
  orbital_distance : orbitalDistance ≤ 4*t
  determinant_distance : determinantDistance ≤ 2*orbitalDistance
  hardy_coulomb_norm : 0 ≤ coulombNorm ∧ coulombNorm ≤ 1
  coupling_difference : |coulomb-pairCoupling| ≤ determinantDistance*coulombNorm
  second_bound : secondDiagonal ≤ 2
  reference_bound : -1 ≤ reference
  quadratic_form : ∀ s, energy (mixing s) =
    (reference - 2*s*(t*coulomb) + s^2*secondDiagonal)/(1+s^2)

theorem centered_rayleigh_quotient (s A B C : ℝ) :
    (A - 2*s*C + s^2*B)/(1+s^2) =
      A + (s^2*(B-A)-2*s*C)/(1+s^2) := by
  have h : 1+s^2 ≠ 0 := by positivity
  field_simp [h]
  ring

theorem two_determinant_reference_upper {State : Type*} (energy : State → ℝ)
    (bounded : BddBelow (range energy)) {Z ref : ℝ}
    (hZ : 16/pairCoupling ≤ Z) (D : TwoDeterminantData (1/Z) energy ref) :
    sInf (range (fun ψ => Z^2 * energy ψ)) ≤ Z^2*ref - pairDrop := by
  have hd : 0 < pairCoupling := by norm_num [pairCoupling]
  have hz : 0 < Z := (by positivity : (0 : ℝ) < 16/pairCoupling).trans_le hZ
  have ht : 0 < 1/Z := one_div_pos.mpr hz
  have htd : 8*(1/Z) ≤ pairCoupling/2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ hz).2
    have h := (div_le_iff₀ hd).1 hZ
    nlinarith only [h]
  have hC : (1/Z)*pairCoupling/2 ≤ (1/Z)*D.coulomb := by
    have hD : |D.coulomb-pairCoupling| ≤ 8*(1/Z) := D.coupling_difference.trans (by
      have h := mul_le_mul (show D.determinantDistance ≤ 8*(1/Z) by
        linarith [D.determinant_distance, D.orbital_distance]) D.hardy_coulomb_norm.2
        D.hardy_coulomb_norm.1 (show 0 ≤ 8*(1/Z) by positivity)
      simpa using h)
    have hh := neg_le_of_abs_le hD
    have h := mul_le_mul_of_nonneg_left (show pairCoupling/2 ≤ D.coulomb by linarith) ht.le
    linarith
  have hS : (1/Z)*pairCoupling/6 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right htd hd.le
    have hdd : pairCoupling^2 ≤ 1 := by norm_num [pairCoupling]
    nlinarith only [h, hdd]
  have hRay := rayleigh_quotient_drop ht.le hd.le hS hC
    (show D.secondDiagonal-ref ≤ 3 by linarith [D.second_bound, D.reference_bound])
  have hb : BddBelow (range (fun ψ => Z^2 * energy ψ)) := by
    obtain ⟨lo, hl⟩ := bounded
    exact ⟨Z^2*lo, by
      rintro _ ⟨ψ, rfl⟩
      exact mul_le_mul_of_nonneg_left (hl (mem_range_self ψ)) (sq_nonneg Z)⟩
  let ψ := D.mixing ((1/Z)*pairCoupling/6)
  refine (csInf_le hb (mem_range_self ψ)).trans ?_
  change Z^2 * energy (D.mixing _) ≤ _
  rw [D.quadratic_form, centered_rayleigh_quotient]
  have hscale : Z^2 * (-((1/Z)*pairCoupling)^2/24) = -pairDrop := by
    unfold pairDrop
    field_simp
  have h' := mul_le_mul_of_nonneg_left hRay (sq_nonneg Z)
  rw [hscale] at h'
  linarith


/-- Continuum interfaces at nuclear charge `Z`. `Det` contains the normalized
rank-two projections, `Density` the trace-two one-body density operators, and
`Exact` the normalized antisymmetric two-electron form domain. All supplied
expectations are scaled by `Z⁻²`. `bare` is the 1s closed shell and
`reference` is the coherent closed shell with orbital proportional to
`exp(-r) * (1 + f(r)/Z)`, where `f` is the radial singles response.

The natural-orbital inputs apply below the bare determinant energy. The
rounding witness is the determinant filling the leading natural orbitals.
The Fock and pair inputs refer to the same coherent determinant energy.

The violation theorems concern fixed `α ∈ (1/2, 1]`. At `α = 1/2`,
the physical lower bound `E_M(2, Z) ≤ E_0(2, Z)` is supplied externally
by Frank–Lieb–Seiringer–Siedentop (2007, Proposition 12). On `[1/2, 1]`,
`power_projection` expresses `P^α = P` for Slater projections, so in
particular `power (1/2) (embed d) = hf d`. `power_bounded` and `power_mono`
express the lower boundedness and pointwise exponent monotonicity that,
together with projector idempotence, give `EPower (1/2) ≤ EPower α ≤ EHF`. -/
structure HeLikeContinuumModel (Z : ℝ) (Det Density Exact : Type*) where
  hf : Det → ℝ
  chf : Density → ℝ
  power : ℝ → Density → ℝ
  exactEnergy : Exact → ℝ
  embed : Det → Density
  bare : Det
  coherent : Det
  chf_projection : ∀ d, chf (embed d) = hf d
  power_projection : ∀ α, 1/2 ≤ α → α ≤ 1 → ∀ d, power α (embed d) = hf d
  power_bounded : ∀ α, 1/2 ≤ α → α ≤ 1 → BddBelow (range (power α))
  power_mono : ∀ α₁ α₂, 1/2 ≤ α₁ → α₁ ≤ α₂ → α₂ ≤ 1 → ∀ γ, power α₁ γ ≤ power α₂ γ
  bare_energy : hf bare = -1+5*(1/Z)/8
  fock : ∀ d, FockReferenceData (1/Z) (hf d) (hf coherent)
  pair : TwoDeterminantData (1/Z) exactEnergy (hf coherent)
  exact_bounded : BddBelow (range exactEnergy)
  rounded : Density → Det
  chf_form : ∀ γ, chf γ ≤ hf bare →
    Σ D : NaturalOrbitalData (1/Z),
      Σ E : RoundedEnergyData D (chf γ) (hf (rounded γ)), NaturalCHFExchangeData E
  power_form : ∀ α, 1/2 < α → α ≤ 1 → ∀ γ, power α γ ≤ hf bare →
    Σ D : NaturalOrbitalData (1/Z),
      Σ E : RoundedEnergyData D (power α γ) (hf (rounded γ)), NaturalPowerExchangeData D E.exchangeChange α

namespace HeLikeContinuumModel

variable {Z : ℝ} {Det Density Exact : Type*} (M : HeLikeContinuumModel Z Det Density Exact)

noncomputable def EHF : ℝ := sInf (range (fun d => Z^2 * M.hf d))
noncomputable def ECHF : ℝ := sInf (range (fun γ => Z^2 * M.chf γ))
noncomputable def EPower (α : ℝ) : ℝ := sInf (range (fun γ => Z^2 * M.power α γ))
noncomputable def E0 : ℝ := sInf (range (fun ψ => Z^2 * M.exactEnergy ψ))
noncomputable def ERef : ℝ := Z^2 * M.hf M.coherent

private theorem hf_candidate_lower (hZ : 256 ≤ Z) (d : Det) :
    M.ERef - 10000/Z^2 ≤ Z^2 * M.hf d := by
  obtain ⟨ht, ht'⟩ := inverse_charge hZ
  have h := mul_le_mul_of_nonneg_left
    (hf_reference_lower_scaled ht.le ht' (M.fock d)) (sq_nonneg Z)
  have hs : Z^2 * (10000 * (1/Z)^4) = 10000/Z^2 := by
    have hz : Z ≠ 0 := by linarith
    field_simp [hz]
  unfold ERef
  rw [mul_sub, hs] at h
  exact h

private theorem hf_bddBelow (hZ : 256 ≤ Z) : BddBelow (range (fun d => Z^2*M.hf d)) :=
  ⟨M.ERef - 10000/Z^2, by rintro _ ⟨d, rfl⟩; exact M.hf_candidate_lower hZ d⟩

private theorem power_bddBelow {α : ℝ} (ha : 1/2 ≤ α) (ha₁ : α ≤ 1) :
    BddBelow (range (fun γ => Z^2 * M.power α γ)) := by
  obtain ⟨lower, hlower⟩ := M.power_bounded α ha ha₁
  refine ⟨Z^2 * lower, ?_⟩
  rintro _ ⟨γ, rfl⟩
  exact mul_le_mul_of_nonneg_left (hlower (mem_range_self γ)) (sq_nonneg Z)

theorem power_le_hf {α : ℝ} (ha : 1/2 ≤ α) (ha₁ : α ≤ 1) : M.EPower α ≤ M.EHF := by
  apply le_csInf ⟨_, mem_range_self M.bare⟩
  rintro _ ⟨d, rfl⟩
  have h : M.EPower α ≤ Z^2 * M.power α (M.embed d) :=
    csInf_le (M.power_bddBelow ha ha₁) (mem_range_self (M.embed d))
  simpa only [M.power_projection α ha ha₁] using h

theorem power_inf_mono {α₁ α₂ : ℝ} (ha₁ : 1/2 ≤ α₁) (h₁₂ : α₁ ≤ α₂)
    (ha₂ : α₂ ≤ 1) : M.EPower α₁ ≤ M.EPower α₂ := by
  apply le_csInf ⟨_, mem_range_self (M.embed M.bare)⟩
  rintro _ ⟨γ, rfl⟩
  have h : M.EPower α₁ ≤ Z^2 * M.power α₁ γ :=
    csInf_le (M.power_bddBelow ha₁ (h₁₂.trans ha₂)) (mem_range_self γ)
  exact h.trans (mul_le_mul_of_nonneg_left (M.power_mono α₁ α₂ ha₁ h₁₂ ha₂ γ) (sq_nonneg Z))

theorem muller_le_power_and_hf {α : ℝ} (ha : 1/2 ≤ α) (ha₁ : α ≤ 1) :
    M.EPower (1/2) ≤ M.EPower α ∧ M.EPower α ≤ M.EHF :=
  ⟨M.power_inf_mono le_rfl ha ha₁, M.power_le_hf ha ha₁⟩

theorem hf_reference_lower (hZ : 256 ≤ Z) : M.ERef - 10000/Z^2 ≤ M.EHF := by
  apply le_csInf ⟨_, mem_range_self M.bare⟩
  rintro _ ⟨d, rfl⟩
  exact M.hf_candidate_lower hZ d

theorem exact_reference_upper (hZ : 16/pairCoupling ≤ Z) : M.E0 ≤ M.ERef - pairDrop :=
  two_determinant_reference_upper M.exactEnergy M.exact_bounded hZ M.pair

private theorem chf_candidate_lower (hZ : 256 ≤ Z) (γ : Density) :
    M.EHF ≤ Z^2*M.chf γ := by
  have hf (d : Det) : M.EHF ≤ Z^2*M.hf d := csInf_le (M.hf_bddBelow hZ) (mem_range_self d)
  by_cases h : M.chf γ ≤ M.hf M.bare
  · obtain ⟨D, _, X⟩ := M.chf_form γ h
    have hc := (chf_rounding_nonneg hZ D.nonneg.2.2.2.1).trans
      (chf_natural_orbital_rounding hZ X)
    exact (hf (M.rounded γ)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Z))
  · exact (hf M.bare).trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg Z))

theorem chf_eq_hf (hZ : 256 ≤ Z) : M.ECHF = M.EHF := by
  have hb : BddBelow (range (fun γ => Z^2*M.chf γ)) :=
    ⟨M.EHF, by rintro _ ⟨γ, rfl⟩; exact M.chf_candidate_lower hZ γ⟩
  apply le_antisymm
  · apply le_csInf ⟨_, mem_range_self M.bare⟩
    rintro _ ⟨d, rfl⟩
    have h := csInf_le hb (mem_range_self (M.embed d))
    simpa only [ECHF, M.chf_projection] using h
  · apply le_csInf ⟨_, mem_range_self (M.embed M.bare)⟩
    rintro _ ⟨γ, rfl⟩
    exact M.chf_candidate_lower hZ γ

theorem power_lower_from_rounding (hZ : 256 ≤ Z) {α : ℝ} (ha : 1/2 < α) (ha₁ : α < 1) :
    M.EHF - powerConstant α * Z^(-powerExponent α) ≤ M.EPower α := by
  obtain ⟨ht, ht'⟩ := inverse_charge hZ
  have hz : 0 < Z := by linarith
  have hC : 0 ≤ powerConstant α := by
    unfold powerConstant
    positivity
  apply le_csInf ⟨_, mem_range_self (M.embed M.bare)⟩
  rintro _ ⟨γ, rfl⟩
  have hf (d : Det) : M.EHF ≤ Z^2*M.hf d := csInf_le (M.hf_bddBelow hZ) (mem_range_self d)
  by_cases h : M.power α γ ≤ M.hf M.bare
  · obtain ⟨D, _, X⟩ := M.power_form α ha ha₁.le γ h
    have hr := mul_le_mul_of_nonneg_left (power_natural_orbital_rounding ht.le ht' ha.le X)
      (sq_nonneg Z)
    have hyoung := (power_young_scaled ha ha₁ hz D.nonneg.2.2.1).trans hr
    have hround := hf (M.rounded γ)
    change M.EHF ≤ Z^2*M.hf (M.rounded γ) at hround
    linarith
  · have hbare := (hf M.bare).trans
      (mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg Z))
    exact (sub_le_self _ (mul_nonneg hC (Real.rpow_nonneg hz.le _))).trans hbare

theorem power_one_eq_hf (hZ : 256 ≤ Z) : M.EPower 1 = M.EHF := by
  obtain ⟨ht, ht'⟩ := inverse_charge hZ
  have lower (γ : Density) : M.EHF ≤ Z^2*M.power 1 γ := by
    have hf (d : Det) : M.EHF ≤ Z^2*M.hf d := csInf_le (M.hf_bddBelow hZ) (mem_range_self d)
    by_cases h : M.power 1 γ ≤ M.hf M.bare
    · obtain ⟨D, E, X⟩ := M.power_form 1 (by norm_num) (by norm_num) γ h
      obtain ⟨hc, hx⟩ := power_exchange_bounds ht.le ht' (by norm_num : (1/2 : ℝ) ≤ 1) X
      rw [Real.rpow_one] at hc
      have hdiff := rounded_energy_change ht.le ht' E
        (show E.exchangeChange ≤ 5*D.ε+7*D.u by linarith [X.exchange_order])
      have he := (rounding_trace_bounds ht.le ht' D).2.2.1
      have htu := mul_le_mul_of_nonneg_right ht' D.nonneg.2.2.2.1
      have hte := mul_le_mul_of_nonneg_left he ht.le
      exact (hf (M.rounded γ)).trans
        (mul_le_mul_of_nonneg_left (by linarith [D.nonneg.2.2.2.1]) (sq_nonneg Z))
    · exact (hf M.bare).trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg Z))
  apply le_antisymm (M.power_le_hf (by norm_num) le_rfl)
  apply le_csInf ⟨_, mem_range_self (M.embed M.bare)⟩
  rintro _ ⟨γ, rfl⟩
  exact lower γ

end HeLikeContinuumModel

/-- A scalar consistency witness for the interface. The real exact states
are the mixing parameters in the two-determinant Rayleigh quotient. -/
theorem heLikeContinuumModel_nonempty {Z : ℝ} (hZ : 256 ≤ Z) :
    Nonempty (HeLikeContinuumModel Z Unit Unit ℝ) := by
  let t : ℝ := 1/Z
  obtain ⟨ht, ht'⟩ : 0 < t ∧ t ≤ 1/256 := inverse_charge hZ
  let ref : ℝ := -1 + 5*t/8
  let orbitals : NaturalOrbitalData t :=
    { δ := 0
      δR := 0
      ε := 0
      u := 0
      leak := 0
      kineticR := 0
      potentialR := 0
      fullKinetic := 0
      fullDirect := 5/8
      fullExchange := 0
      fullEnergy := ref
      nonneg := by norm_num
      direct_full_nonneg := by norm_num
      energy_full := by dsimp [ref]; ring
      below_bare := le_rfl
      kinetic_full := by norm_num
      hardy_full := Real.sqrt_nonneg _
      ky_fan := by norm_num
      head_occupation := by norm_num
      leakage := by norm_num
      tail_spectrum := by norm_num
      kinetic := by norm_num
      hardy_potential := by norm_num }
  let roundedEnergy : RoundedEnergyData orbitals ref ref :=
    { oneBodyChange := 0
      directChange := 0
      exchangeChange := 0
      one_body := by norm_num [orbitals]
      direct := by norm_num [orbitals]
      input_energy := rfl
      energy := by simp }
  let powerExchange (α : ℝ) : NaturalPowerExchangeData orbitals 0 α :=
    { cross := 0
      tail := 0
      hsSq := 0
      gradSq := 0
      exchange_order := by norm_num
      cross_hardy := by norm_num [orbitals]
      hs_spectral := Real.rpow_nonneg (by norm_num [orbitals]) _
      grad_spectral := by norm_num [orbitals]
      hardy := ⟨le_rfl, le_rfl, Real.sqrt_nonneg _⟩ }
  let exactEnergy (s : ℝ) : ℝ := (ref - 2*s*(t*pairCoupling) + s^2*ref)/(1+s^2)
  have hExact : BddBelow (range exactEnergy) := by
    refine ⟨ref - t*pairCoupling, ?_⟩
    rintro _ ⟨s, rfl⟩
    dsimp only [exactEnergy]
    apply (le_div_iff₀ (by positivity)).2
    have hc : 0 ≤ t*pairCoupling := mul_nonneg ht.le (by norm_num [pairCoupling])
    nlinarith only [mul_nonneg hc (sq_nonneg (s-1))]
  refine ⟨{
    hf := fun _ => ref
    chf := fun _ => ref
    power := fun _ _ => ref
    exactEnergy := exactEnergy
    embed := id
    bare := ()
    coherent := ()
    chf_projection := fun _ => rfl
    power_projection := fun _ _ _ _ => rfl
    power_bounded := fun _ _ _ => ⟨ref, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    power_mono := fun _ _ _ _ _ _ => le_rfl
    bare_energy := rfl
    fock := fun _ =>
      { e := 0
        kinetic := 0
        diagonal := 0
        offDiagonal := 0
        direct := 0
        exchange := 0
        residualHS := 0
        crossHS := 0
        occupiedEnergy := -1/2
        overlapSq := 0
        potentialDifference := 0
        responseNorm := 0
        responsePotential := 0
        nonneg := by norm_num
        occupied_energy := by norm_num
        overlap_bound := sq_nonneg _
        spectral_form := by norm_num
        kinetic_form := by norm_num
        potential_difference := by positivity
        response_norm := by norm_num
        response_potential := by norm_num
        occupied_residual := by norm_num
        cross_bound := Real.sqrt_nonneg _
        off_diagonal_bound := by norm_num
        exchange_hardy := by constructor <;> norm_num
        expansion := by simp }
    pair :=
      { mixing := id
        coulomb := pairCoupling
        secondDiagonal := ref
        determinantDistance := 0
        orbitalDistance := 0
        coulombNorm := 0
        orbital_distance := by positivity
        determinant_distance := by norm_num
        hardy_coulomb_norm := by norm_num
        coupling_difference := by simp
        second_bound := by dsimp [ref]; linarith
        reference_bound := by dsimp [ref]; linarith
        quadratic_form := fun _ => rfl }
    exact_bounded := hExact
    rounded := id
    chf_form := fun _ _ => ⟨orbitals, roundedEnergy,
      { ordinaryExchange := 0
        ordinaryPower := powerExchange 1
        correction := 0
        hsSq := 0
        gradSq := 0
        exchange_split := by norm_num [roundedEnergy]
        correction_hs := by norm_num [orbitals]
        correction_gradient := by norm_num [orbitals]
        hardy := ⟨le_rfl, le_rfl, Real.sqrt_nonneg _⟩ }⟩
    power_form := fun α _ _ _ _ => ⟨orbitals, roundedEnergy, powerExchange α⟩ }⟩

private theorem basic_charge_threshold {Z : ℝ} (hZ : 57397 ≤ Z) :
    256 ≤ Z ∧ 16/pairCoupling ≤ Z ∧ 10000/Z^2 ≤ pairDrop/4 := by
  have hz : 0 < Z := by linarith
  refine ⟨by linarith, le_trans (by norm_num [pairCoupling]) hZ, ?_⟩
  have hsq : (57397 : ℝ)^2 ≤ Z^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hZ) (show 0 ≤ Z+57397 by positivity)]
  calc
    _ ≤ 10000/(57397 : ℝ)^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
    _ ≤ _ := by rw [pair_drop_exact]; norm_num

theorem chf_he_like_lower_bound_disproof {Z : ℝ} {Det Density Exact : Type*}
    (M : HeLikeContinuumModel Z Det Density Exact) (hZ : 57397 ≤ Z) :
    392/43046721 ≤ M.ECHF - M.E0 := by
  obtain ⟨hz₁, hz₂, hz₃⟩ := basic_charge_threshold hZ
  rw [M.chf_eq_hf hz₁]
  have hu := M.exact_reference_upper hz₂
  have hl := M.hf_reference_lower hz₁
  rw [pair_drop_exact] at hz₃ hu
  linarith

theorem power_functional_alpha_one {Z : ℝ} {Det Density Exact : Type*}
    (M : HeLikeContinuumModel Z Det Density Exact) (hZ : 57397 ≤ Z) :
    392/43046721 ≤ M.EPower 1 - M.E0 := by
  rw [M.power_one_eq_hf (by linarith), ← M.chf_eq_hf (by linarith)]
  exact chf_he_like_lower_bound_disproof M hZ

theorem chf_he_like_gap_positive : (0 : ℝ) < 392/43046721 := by norm_num

private theorem power_error_threshold {Z α : ℝ} {Det Density Exact : Type*}
    (M : HeLikeContinuumModel Z Det Density Exact) (ha : 1/2 < α) (ha₁ : α < 1)
    (hZ : 57397 ≤ Z) (herr : powerConstant α * Z^(-powerExponent α) ≤ pairDrop/4) :
    784/129140163 ≤ M.EPower α - M.E0 := by
  obtain ⟨hz₁, hz₂, hz₃⟩ := basic_charge_threshold hZ
  have hpow := M.power_lower_from_rounding hz₁ ha ha₁
  have hu := M.exact_reference_upper hz₂
  have hl := M.hf_reference_lower hz₁
  rw [pair_drop_exact] at hz₃ hu herr
  linarith

/-- The real charge cutoff. The ceiling gives the integer charge cutoff. -/
noncomputable def chargeThreshold (α : ℝ) : ℝ :=
  max 57397 ((4*powerConstant α/pairDrop)^(1/powerExponent α))

theorem power_functional_sharp_threshold_general
    (α : ℝ) (ha : 1/2 < α) (ha₁ : α < 1) :
    ∃ Z₀ : ℝ, Z₀ = chargeThreshold α ∧
    ∀ (Z : ℝ) (Det Density Exact : Type*) (M : HeLikeContinuumModel Z Det Density Exact),
      Z₀ ≤ Z → 784/129140163 ≤ M.EPower α - M.E0 := by
  refine ⟨chargeThreshold α, rfl, ?_⟩
  intro Z Det Density Exact M hZ
  have hb : 57397 ≤ Z := (le_max_left _ _).trans hZ
  have hz : 0 < Z := by linarith
  have hg : 0 < pairDrop := by rw [pair_drop_exact]; norm_num
  have hp : 0 < powerExponent α := div_pos (by linarith) (sub_pos.mpr ha₁)
  have hC : 0 < powerConstant α := by unfold powerConstant; positivity
  have hcut : (4*powerConstant α/pairDrop)^(1/powerExponent α) ≤ Z :=
    (le_max_right _ _).trans hZ
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hcut hp.le
  rw [← Real.rpow_mul (by positivity : 0 ≤ 4*powerConstant α/pairDrop),
    one_div_mul_cancel (ne_of_gt hp), Real.rpow_one] at h
  apply power_error_threshold M ha ha₁ hb
  rw [Real.rpow_neg hz.le, ← div_eq_mul_inv]
  have hzpow := Real.rpow_pos_of_pos hz (powerExponent α)
  apply (div_le_iff₀ hzpow).2
  have hh := (div_le_iff₀ hg).1 h
  nlinarith only [hh]

/-- Raise the inequality `C Z^(-p) ≤ g/4` to a positive integer power,
so its certification requires only rational arithmetic. -/
private theorem rational_power_error {Z α base coefficient : ℝ} {m k l : ℕ}
    (hz : 0 < Z) (hm : 0 < m) (hb : 0 < base) (_hc : 0 ≤ coefficient)
    (hC : powerConstant α = coefficient * base^((k : ℝ)/(m : ℝ)))
    (hp : powerExponent α = (l : ℝ)/(m : ℝ))
    (hn : (4*coefficient/pairDrop)^m * base^k ≤ Z^l) :
    powerConstant α * Z^(-powerExponent α) ≤ pairDrop/4 := by
  have hg : 0 < pairDrop := by rw [pair_drop_exact]; norm_num
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e₁ : (base^((k : ℝ)/(m : ℝ)))^m = base^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, div_mul_cancel₀ _ hm'.ne',
      Real.rpow_natCast]
  have e₂ : (Z^((l : ℝ)/(m : ℝ)))^m = Z^l := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le, div_mul_cancel₀ _ hm'.ne',
      Real.rpow_natCast]
  have hpower : 4*coefficient/pairDrop * base^((k : ℝ)/(m : ℝ)) ≤ Z^((l : ℝ)/(m : ℝ)) := by
    apply le_of_pow_le_pow_left₀ (n := m) (Nat.ne_of_gt hm) (by positivity)
    rwa [mul_pow, e₁, e₂]
  rw [hC, hp, Real.rpow_neg hz.le, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hz _)).2
  have hh := (div_le_iff₀ hg).1
    (show (4*coefficient*base^((k : ℝ)/(m : ℝ)))/pairDrop ≤ Z^((l : ℝ)/(m : ℝ)) by
      calc
        _ = (4*coefficient/pairDrop) * base^((k : ℝ)/(m : ℝ)) := by ring
        _ ≤ _ := hpower)
  nlinarith only [hh]

theorem power_functional_alpha_three_quarters {Z : ℝ} {Det Density Exact : Type*}
    (M : HeLikeContinuumModel Z Det Density Exact) (hZ : 298243 ≤ Z) :
    784/129140163 ≤ M.EPower (3/4) - M.E0 := by
  apply power_error_threshold M (by norm_num) (by norm_num) (by linarith)
  apply rational_power_error (m := 1) (k := 3) (l := 2) (base := 60) (coefficient := 5/4)
    (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [powerConstant]) (by norm_num [powerExponent])
  calc
    _ ≤ (298243 : ℝ)^2 := by norm_num [pair_drop_exact]
    _ ≤ _ := by gcongr

theorem power_functional_alpha_two_thirds {Z : ℝ} {Det Density Exact : Type*}
    (M : HeLikeContinuumModel Z Det Density Exact) (hZ : 1561785796 ≤ Z) :
    784/129140163 ≤ M.EPower (2/3) - M.E0 := by
  apply power_error_threshold M (by norm_num) (by norm_num) (by linarith)
  apply rational_power_error (m := 1) (k := 2) (l := 1) (base := 160/3) (coefficient := 5/3)
    (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [powerConstant]) (by norm_num [powerExponent])
  calc
    _ ≤ (1561785796 : ℝ)^1 := by norm_num [pair_drop_exact]
    _ ≤ _ := by gcongr

theorem power_functional_alpha_three_fifths {Z : ℝ} {Det Density Exact : Type*}
    (M : HeLikeContinuumModel Z Det Density Exact) (hZ : 48010279012118003 ≤ Z) :
    784/129140163 ≤ M.EPower (3/5) - M.E0 := by
  apply power_error_threshold M (by norm_num) (by norm_num) (by linarith)
  apply rational_power_error (m := 2) (k := 3) (l := 1) (base := 48) (coefficient := 2)
    (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [powerConstant]) (by norm_num [powerExponent])
  calc
    _ ≤ (48010279012118003 : ℝ)^1 := by norm_num [pair_drop_exact]
    _ ≤ _ := by gcongr

theorem power_gap_positive : (0 : ℝ) < 784/129140163 := by norm_num

end PowerFunctionalSharpThreshold
