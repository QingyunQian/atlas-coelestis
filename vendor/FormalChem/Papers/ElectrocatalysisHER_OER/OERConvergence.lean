import Papers.ElectrocatalysisHER_OER.OERKingAltman
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section

open Set
open scoped BigOperators

namespace Papers.ElectrocatalysisHER_OER.OERConvergence

open OERKingAltman
open ChemPaperLib.SurfaceAndCatalysis ChemPaperLib.Dynamics


def mean4 (z : V) : ℝ := (∑ i, z i) / 4

theorem cycle_identity (z : V) :
    (∑ i, (z (i + 1) - z i)^2) -
      2 * (∑ i, (z i - mean4 z)^2) =
      (1 / 2 : ℝ) * (z 0 - z 1 + z 2 - z 3)^2 := by
  simp only [mean4, Fin.sum_univ_four]
  ring!

theorem cycle_poincare (z : V) :
    2 * (∑ i, (z i - mean4 z)^2) ≤ ∑ i, (z (i + 1) - z i)^2 := by
  nlinarith only [cycle_identity z, sq_nonneg (z 0 - z 1 + z 2 - z 3)]

def relative (q p : V) (i : I) : ℝ := (p i - q i) / q i

def conductance (u v q : V) (i : I) : ℝ :=
  u i * q i + v i * q (i + 1)

def dissipation (u v q p : V) : ℝ :=
  ∑ i, conductance u v q i *
    (relative q p (i + 1) - relative q p i)^2

def rate (u v q : V) : ℝ := (∑ i, (conductance u v q i)⁻¹)⁻¹

theorem rate_pos {u v q : V}
    (hu : Positive u) (hv : Positive v) (hq : Positive q) :
    0 < rate u v q := by
  have h (i : I) : 0 < conductance u v q i :=
    add_pos (mul_pos (hu i) (hq i)) (mul_pos (hv i) (hq (i + 1)))
  exact inv_pos.mpr (Finset.sum_pos (fun i _ => inv_pos.mpr (h i)) Finset.univ_nonempty)

theorem energy_nonneg {q : V} (hq : Positive q) (p : V) :
    0 ≤ oerChiSq q p :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq i).le

private theorem edge_square (a b x y j : ℝ) (h : a - b = j) :
    2 * (y - x) * (a*x - b*y + j) =
      -(a+b) * (y-x)^2 + j * (y^2-x^2) + 2*j*(y-x) := by
  rw [← h]
  ring

private theorem energy_pairing {u v : V}
    (hu : Positive u) (hv : Positive v) (p : V) :
    (∑ i, 2 * relative (oerSteady u v) p i * oerVF u v p i) =
      -dissipation u v (oerSteady u v) p := by
  let q := oerSteady u v
  let z := relative q p
  let j := oerNetFlux u v
  have hq : Positive q := treeπ_pos hu hv
  have cur (i : I) : u i * q i - v i * q (i + 1) = j :=
    stationary_flux hu hv i
  have rep (i : I) : q i * z i = p i - q i := by
    dsimp [z, relative]
    field_simp [(hq i).ne']
  have ep (i : I) : oerEdgeFlux u v p i =
      (u i*q i)*z i - (v i*q (i+1))*z (i+1) + j := by
    unfold oerEdgeFlux
    linear_combination -u i * rep i + v i * rep (i+1) + cur i
  change (∑ i, 2*z i*oerVF u v p i) = -dissipation u v q p
  calc
    _ = ∑ i, 2*(z (i+1)-z i)*oerEdgeFlux u v p i := by
      simp only [Fin.sum_univ_four, oerVF]
      ring!
    _ = ∑ i, (-(conductance u v q i)*(z (i+1)-z i)^2 +
        j*(z (i+1)^2-z i^2) + 2*j*(z (i+1)-z i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ep]
      exact edge_square _ _ _ _ _ (cur i)
    _ = _ := by
      change (∑ i, (-(conductance u v q i)*(z (i+1)-z i)^2 +
        j*(z (i+1)^2-z i^2) + 2*j*(z (i+1)-z i))) =
        -(∑ i, conductance u v q i * (z (i+1)-z i)^2)
      simp only [Fin.sum_univ_four]
      ring!

theorem energy_hasDerivAt {u v : V} (hu : Positive u) (hv : Positive v)
    {p : ℝ → V} {t : ℝ} (hp : HasDerivAt p (oerVF u v (p t)) t) :
    HasDerivAt (fun s => oerChiSq (oerSteady u v) (p s))
      (-dissipation u v (oerSteady u v) (p t)) t := by
  let q := oerSteady u v
  have hi (i : I) :
      HasDerivAt (fun s => (p s i - q i)^2 / q i)
        (2 * relative q (p t) i * oerVF u v (p t) i) t := by
    have H := ((((hasDerivAt_pi.mp hp i).sub
      (hasDerivAt_const t (q i))).pow 2).div_const (q i))
    apply H.congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_zero, Pi.sub_apply, relative]
    ring
  exact (HasDerivAt.fun_sum (fun i _ => hi i)).congr_deriv
    (energy_pairing hu hv (p t))

theorem coercive {u v q : V} (hu : Positive u) (hv : Positive v)
    (hq : Positive q) (hq₁ : IsProb q) {p : V} (hp : (∑ i, p i) = 1) :
    2 * rate u v q * oerChiSq q p ≤ dissipation u v q p := by
  let z := relative q p
  let m := mean4 z
  let k := rate u v q
  have hz (i : I) : q i * z i = p i - q i := by
    dsimp [z, relative]
    field_simp [(hq i).ne']
  have hmean : (∑ i, q i*z i) = 0 := by
    simp only [hz, Finset.sum_sub_distrib, hp, hq₁.2, sub_self]
  have hE : oerChiSq q p = ∑ i, q i * z i^2 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [z, relative]
    field_simp [(hq i).ne']
  have hvar : (∑ i, q i*(z i-m)^2) =
      (∑ i, q i*z i^2) - 2*m*(∑ i, q i*z i) + m^2*(∑ i, q i) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hmean, hq₁.2, ← hE] at hvar
  have hvle : (∑ i, q i*(z i-m)^2) ≤ ∑ i, (z i-m)^2 := by
    apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_right (prob_le_one hq₁ i)
      (sq_nonneg (z i-m))
  have hP := cycle_poincare z
  change 2 * (∑ i, (z i-m)^2) ≤ ∑ i, (z (i+1)-z i)^2 at hP
  have hgap : 2*oerChiSq q p ≤ ∑ i, (z (i+1)-z i)^2 := by
    nlinarith only [hvar, hvle, hP, sq_nonneg m]
  have hk : 0 < k := rate_pos hu hv hq
  calc
    2 * rate u v q * oerChiSq q p = k*(2*oerChiSq q p) := by
      dsimp [k]; ring
    _ ≤ k*(∑ i, (z (i+1)-z i)^2) :=
      mul_le_mul_of_nonneg_left hgap hk.le
    _ = ∑ i, k*(z (i+1)-z i)^2 := Finset.mul_sum ..
    _ ≤ dissipation u v q p := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (show k ≤ conductance u v q i by
          have hc (j : I) : 0 < conductance u v q j :=
            add_pos (mul_pos (hu j) (hq j)) (mul_pos (hv j) (hq (j+1)))
          have hi := Finset.single_le_sum
            (f := fun j => (conductance u v q j)⁻¹)
            (fun j _ => (inv_pos.mpr (hc j)).le) (Finset.mem_univ i)
          simpa [k, rate] using inv_anti₀ (inv_pos.mpr (hc i)) hi) (sq_nonneg _)

theorem stationary_unique {u v p : V} (hu : Positive u) (hv : Positive v)
    (hp : (∑ i, p i) = 1) (hs : oerVF u v p = 0) : p = oerSteady u v := by
  let q := oerSteady u v
  have hq : Positive q := treeπ_pos hu hv
  have hpair := energy_pairing hu hv p
  simp only [hs, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hpair
  have hco := coercive hu hv hq (treeπ_isProb hu hv) hp
  have hk : 0 < rate u v q := rate_pos hu hv hq
  have hzero : oerChiSq q p = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (energy_nonneg hq p) (Ne.symm hn)
    have hprod : 0 < 2 * rate u v q * oerChiSq q p := by positivity
    change 0 = -dissipation u v q p at hpair
    linarith
  funext i
  have hi : (p i - q i)^2 / q i ≤ oerChiSq q p :=
    Finset.single_le_sum
      (fun j _ => div_nonneg (sq_nonneg (p j - q j)) (hq j).le) (Finset.mem_univ i)
  rw [hzero] at hi
  have hi' := (div_le_iff₀ (hq i)).mp hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by simpa using hi') (sq_nonneg _)))

-- The conserved quantity is valid for signed, mass-one trajectories as well.
theorem mass_const {u v : V} {p : ℝ → V}
    (h : ∀ t, HasDerivAt p (oerVF u v (p t)) t) (t : ℝ) :
    (∑ i, p t i) = ∑ i, p 0 i := by
  let m := fun s : ℝ => ∑ i, p s i
  have hm (s : ℝ) : HasDerivAt m 0 s :=
    (HasDerivAt.fun_sum
      (fun i _ => hasDerivAt_pi.mp (h s) i)).congr_deriv
        (rhs_mass u v (p s))
  exact is_const_of_deriv_eq_zero (fun s => (hm s).differentiableAt)
    (fun s => (hm s).deriv) t 0

theorem energy_decay {u v : V} (hu : Positive u) (hv : Positive v)
    {p : ℝ → V} (h : ∀ t, HasDerivAt p (oerVF u v (p t)) t)
    (hp : (∑ i, p 0 i) = 1) {t : ℝ} (ht : 0 ≤ t) :
    oerChiSq (oerSteady u v) (p t) ≤ oerChiSq (oerSteady u v) (p 0) *
      Real.exp (-(2 * rate u v (oerSteady u v)) * t) := by
  let q := oerSteady u v
  let k := rate u v q
  let F := fun s : ℝ => Real.exp ((2*k)*s) * oerChiSq q (p s)
  have H (s : ℝ) :
      HasDerivAt F
        (Real.exp ((2*k)*s) * (2*k*oerChiSq q (p s) -
          dissipation u v q (p s))) s := by
    have A := (hasDerivAt_const_mul (x := s) (2*k)).exp
    have B := energy_hasDerivAt hu hv (h s)
    apply (A.mul B).congr_deriv
    ring
  have anti : Antitone F := by
    apply antitone_of_deriv_nonpos (fun s => (H s).differentiableAt)
    intro s
    rw [(H s).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    exact sub_nonpos.mpr (coercive hu hv (treeπ_pos hu hv)
      (treeπ_isProb hu hv) ((mass_const h s).trans hp))
  have hh := anti ht
  change Real.exp ((2*k)*t)*oerChiSq q (p t) ≤
    Real.exp ((2*k)*0)*oerChiSq q (p 0) at hh
  simp only [mul_zero, Real.exp_zero, one_mul] at hh
  change oerChiSq q (p t) ≤ oerChiSq q (p 0) * Real.exp (-(2*k)*t)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hh)

private theorem l1_sq {q : V} (hq : Positive q) (h₁ : IsProb q) (p : V) :
    (∑ i, |p i - q i|)^2 ≤ oerChiSq q p := by
  have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i => |p i - q i|) (f := q)
    (g := fun i => (p i - q i)^2 / q i)
    (fun i _ => (hq i).le)
    (fun i _ => div_nonneg (sq_nonneg _) (hq i).le)
    (fun i _ => by
      rw [sq_abs]
      exact le_of_eq (by field_simp [(hq i).ne']))
  simpa [oerChiSq, h₁.2] using H

theorem l1_exponential_convergence {u v : V}
    (hu : Positive u) (hv : Positive v) {p : ℝ → V}
    (h : ∀ t, HasDerivAt p (oerVF u v (p t)) t)
    (hp : (∑ i, p 0 i) = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, |p t i - oerSteady u v i|) ≤
      Real.sqrt (oerChiSq (oerSteady u v) (p 0)) *
        Real.exp (-rate u v (oerSteady u v) * t) := by
  let q := oerSteady u v
  let k := rate u v q
  have H := (l1_sq (treeπ_pos hu hv) (treeπ_isProb hu hv) (p t)).trans
    (energy_decay hu hv h hp ht)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  rw [mul_pow, Real.sq_sqrt (energy_nonneg (treeπ_pos hu hv) _)]
  have he : Real.exp (-(2*k)*t) = Real.exp (-k*t)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  change (∑ i, |p t i-q i|)^2 ≤ oerChiSq q (p 0)*Real.exp (-(2*k)*t) at H
  rw [he] at H
  exact H

/- Global solution and forward invariance. -/

def generator (u v : V) : V →L[ℝ] V where
  toFun := oerVF u v
  map_add' x y := by
    funext i
    simp [oerVF, oerEdgeFlux]
    ring
  map_smul' c x := by
    funext i
    simp [oerVF, oerEdgeFlux, smul_eq_mul]
    ring
  cont := by
    unfold oerVF oerEdgeFlux
    fun_prop

def drain (u v : V) : ℝ := ∑ i, (u i + v (i-1))

def shifted (u v : V) : V →L[ℝ] V :=
  generator u v + drain u v • (1 : V →L[ℝ] V)

private theorem shifted_nonneg {u v : V} (hu : Positive u) (hv : Positive v)
    {p : V} (hp : ∀ i, 0 ≤ p i) (i : I) :
    0 ≤ shifted u v p i := by
  have hd : u i + v (i-1) ≤ drain u v :=
    Finset.single_le_sum
      (fun j _ => add_nonneg (hu j).le (hv (j-1)).le) (Finset.mem_univ i)
  change 0 ≤ oerVF u v p i + drain u v * p i
  simp only [oerVF, oerEdgeFlux, sub_add_cancel]
  nlinarith only [mul_nonneg (hu (i-1)).le (hp (i-1)),
    mul_nonneg (hv i).le (hp (i+1)), mul_nonneg (sub_nonneg.mpr hd) (hp i)]

private theorem exp_shifted_nonneg {u v : V}
    (hu : Positive u) (hv : Positive v) {p : V} (hp : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : 0 ≤ t) (i : I) :
    0 ≤ (NormedSpace.exp (t • shifted u v)) p i := by
  let B := shifted u v
  have powpos (n : ℕ) : ∀ j, 0 ≤ (((t • B)^n) p) j := by
    induction n with
    | zero =>
        simpa using hp
    | succ n ih =>
        intro j
        rw [pow_succ']
        change 0 ≤ t * (shifted u v (((t • B)^n) p) j)
        exact mul_nonneg ht (shifted_nonneg hu hv ih j)
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)
  have hvect := (ContinuousLinearMap.apply ℝ V p).hasSum hs
  have hcoord := Pi.hasSum.mp hvect i
  change 0 ≤ ((ContinuousLinearMap.apply ℝ V p) (NormedSpace.exp (t • B))) i
  rw [← hcoord.tsum_eq]
  apply tsum_nonneg
  intro n
  change 0 ≤ (n.factorial : ℝ)⁻¹ * ((((t • B)^n) p) i)
  exact mul_nonneg (by positivity) (powpos n i)

def trajectory (u v p : V) (t : ℝ) : V :=
  Real.exp (-(drain u v)*t) • ((NormedSpace.exp (t • shifted u v)) p)

@[simp] theorem trajectory_zero (u v p : V) :
    trajectory u v p 0 = p := by
  simp [trajectory, NormedSpace.exp_zero]

theorem trajectory_deriv (u v p : V) (t : ℝ) :
    HasDerivAt (trajectory u v p) (oerVF u v (trajectory u v p t)) t := by
  let c := drain u v
  let B := shifted u v
  let Y := fun s : ℝ => (NormedSpace.exp (s • B)) p
  have hy : HasDerivAt Y (B (Y t)) t := by
    simpa [Y, mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t p)
  have he := (hasDerivAt_const_mul (x := t) (-c)).exp
  apply (he.smul hy).congr_deriv
  funext i
  change Real.exp (-c*t) * (oerVF u v (Y t) i + c*Y t i) +
      (Real.exp (-c*t) * (-c)) * Y t i =
    oerVF u v (Real.exp (-c*t) • Y t) i
  simp only [oerVF, oerEdgeFlux, Pi.smul_apply, smul_eq_mul]
  ring

theorem trajectory_prob {u v p : V} (hu : Positive u) (hv : Positive v)
    (hp : IsProb p) {t : ℝ} (ht : 0 ≤ t) : IsProb (trajectory u v p t) := by
  constructor
  · intro i
    exact mul_nonneg (Real.exp_pos _).le (exp_shifted_nonneg hu hv hp.1 ht i)
  · simpa only [trajectory_zero] using
      (mass_const (trajectory_deriv u v p) t).trans
        (show (∑ i, trajectory u v p 0 i) = 1 by simpa using hp.2)

theorem trajectory_forward (u v p : V) : IsForwardSolutionIci (oerVF u v) p (trajectory u v p) :=
  ⟨trajectory_zero u v p, fun t _ => (trajectory_deriv u v p t).hasDerivWithinAt⟩

theorem forward_unique {u v p : V} {x y : ℝ → V}
    (hx : IsForwardSolutionIci (oerVF u v) p x) (hy : IsForwardSolutionIci (oerVF u v) p y) :
    EqOn x y (Ici (0 : ℝ)) := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hs => hs.1
  have cx : ContinuousOn x (Ici (0 : ℝ)) :=
    fun s hs => (hx.2 s hs).continuousWithinAt
  have cy : ContinuousOn y (Ici (0 : ℝ)) :=
    fun s hs => (hy.2 s hs).continuousWithinAt
  have H : EqOn x y (Icc (0 : ℝ) t) :=
    ODE_solution_unique (v := fun _ : ℝ => generator u v)
      (fun _ => (generator u v).lipschitzWith)
      (cx.mono hsub)
      (fun s hs => (hx.2 s hs.1).mono (fun _ hz => le_trans hs.1 hz))
      (cy.mono hsub)
      (fun s hs => (hy.2 s hs.1).mono (fun _ hz => le_trans hs.1 hz))
      (hx.1.trans hy.1.symm)
  exact H ⟨ht, le_rfl⟩

theorem oer_existsUnique_steady_and_exp_convergence (u v : Fin 4 → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    let π := oerSteady u v
    let γ := oerDecayRate u v
    0 < γ ∧ OpenSimplex (Fin 4) π ∧ ClosedSimplex (Fin 4) π ∧ oerVF u v π = 0 ∧
    (∀ i, oerEdgeFlux u v π i = oerNetFlux u v) ∧
    (∀ z, ClosedSimplex (Fin 4) z → oerVF u v z = 0 → z = π) ∧
    ∀ θ₀, ClosedSimplex (Fin 4) θ₀ → ∃ θ, IsGlobalForwardSolution (oerVF u v) θ₀ θ ∧
      (∀ y, IsGlobalForwardSolution (oerVF u v) θ₀ y → EqOn y θ (Ici 0)) ∧
      ∀ t ≥ 0, ClosedSimplex (Fin 4) (θ t) ∧
        oerChiSq π (θ t) ≤ oerChiSq π θ₀ * Real.exp (-2 * γ * t) ∧
        oerL1 π (θ t) ≤ Real.sqrt (oerChiSq π θ₀) * Real.exp (-γ * t) := by
  have hπ := treeπ_isProb hu hv
  refine ⟨rate_pos hu hv (treeπ_pos hu hv), ⟨treeπ_pos hu hv, hπ.2⟩, hπ,
    rhs_treeπ_eq_zero hu hv, stationary_flux hu hv, fun _ hz => stationary_unique hu hv hz.2, ?_⟩
  intro p hp
  have hsol := trajectory_forward u v p
  refine ⟨trajectory u v p, ⟨hsol, fun t _ => trajectory_deriv u v p t⟩,
    fun y hy => forward_unique hy.1 hsol, ?_⟩
  intro t ht
  have h₀ : (∑ i, trajectory u v p 0 i) = 1 := by simpa using hp.2
  refine ⟨trajectory_prob hu hv hp ht, ?_, ?_⟩
  · simpa only [trajectory_zero, neg_mul, rate, oerDecayRate, conductance] using energy_decay hu hv (trajectory_deriv u v p) h₀ ht
  · simpa only [trajectory_zero, rate, oerDecayRate, conductance, oerL1] using l1_exponential_convergence hu hv (trajectory_deriv u v p) h₀ ht

end Papers.ElectrocatalysisHER_OER.OERConvergence
