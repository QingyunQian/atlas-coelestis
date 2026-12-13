import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Physical-spin Müller shell mechanisms

The monopole energies use spatial orbitals of multiplicity `K` and physical
spin multiplicity two. The residual estimate applies to an arbitrary trial
vector in the domain of the stated linear operator. The hydrogenic arithmetic
uses scaled coordinates with nuclear charge one.
-/

namespace MullerQ2ShellMechanism

open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory

private theorem quadratic_sq (a b x : ℝ) (ha : a ≠ 0) :
    a * x ^ 2 - 2 * b * x = -b ^ 2 / a + a * (x - b / a) ^ 2 := by
  field_simp
  ring

section Monopole

/-- Closed-shell MP2 doubles sum with the monopole exchange subtracted on
each diagonal pair of spatial orbitals. -/
noncomputable def mp2Monopole (K : ℕ) (Δ F0 : ℝ) : ℝ :=
  -(1 / (2 * Δ)) * ∑ m : Fin K, ∑ n : Fin K,
    F0 * (2 * F0 - if m = n then F0 else 0)

theorem mp2Monopole_eq (K : ℕ) (Δ F0 : ℝ) :
    mp2Monopole K Δ F0 = -((K : ℝ) * (2 * K - 1)) * F0 ^ 2 / (2 * Δ) := by
  have hterm (m n : Fin K) :
      F0 * (2 * F0 - if m = n then F0 else 0) =
        2 * F0 ^ 2 - (if m = n then F0 ^ 2 else 0) := by
    split_ifs <;> ring
  have hrow (m : Fin K) :
      (∑ n : Fin K, (2 * F0 ^ 2 - if m = n then F0 ^ 2 else 0)) =
        (K : ℝ) * (2 * F0 ^ 2) - F0 ^ 2 := by
    rw [Finset.sum_sub_distrib]
    simp
  simp only [mp2Monopole, hterm, hrow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Physical-spin Müller quadratic functional on the monopole amplitudes. -/
noncomputable def mullerMonopole (K : ℕ) (Δ F0 : ℝ) (t : Fin K → ℝ) : ℝ :=
  ∑ m, (2 * Δ * (t m) ^ 2 - 2 * F0 * t m)

/-- The value at the constant stationary amplitude. -/
noncomputable def mullerMonopoleOpt (K : ℕ) (Δ F0 : ℝ) : ℝ :=
  mullerMonopole K Δ F0 (fun _ => F0 / (2 * Δ))

theorem mullerMonopole_square (K : ℕ) (Δ F0 : ℝ) (hΔ : 0 < Δ)
    (t : Fin K → ℝ) :
    mullerMonopole K Δ F0 t =
      -(K : ℝ) * F0 ^ 2 / (2 * Δ) + ∑ m, 2 * Δ * (t m - F0 / (2 * Δ)) ^ 2 := by
  have ha : 2 * Δ ≠ 0 := by positivity
  simp only [mullerMonopole, quadratic_sq (2 * Δ) F0 _ ha, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem mullerMonopole_lower (K : ℕ) (Δ F0 : ℝ) (hΔ : 0 < Δ) (t : Fin K → ℝ) :
    -(K : ℝ) * F0 ^ 2 / (2 * Δ) ≤ mullerMonopole K Δ F0 t := by
  rw [mullerMonopole_square K Δ F0 hΔ t]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem mullerMonopoleOpt_eq (K : ℕ) (Δ F0 : ℝ) (hΔ : 0 < Δ) :
    mullerMonopoleOpt K Δ F0 = -(K : ℝ) * F0 ^ 2 / (2 * Δ) := by
  rw [mullerMonopoleOpt, mullerMonopole_square K Δ F0 hΔ]
  simp

theorem mullerMonopole_minimum (K : ℕ) (Δ F0 : ℝ) (hΔ : 0 < Δ) (hF0 : 0 < F0) :
    0 < F0 / (2 * Δ) ∧
      IsLeast (Set.range (mullerMonopole K Δ F0)) (mullerMonopoleOpt K Δ F0) := by
  refine ⟨by positivity, ⟨⟨fun _ => F0 / (2 * Δ), rfl⟩, ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  rw [mullerMonopoleOpt_eq K Δ F0 hΔ]
  exact mullerMonopole_lower K Δ F0 hΔ t

theorem monopole_muller_minus_mp2 (K : ℕ) (Δ F0 : ℝ) (hΔ : 0 < Δ) :
    mullerMonopoleOpt K Δ F0 - mp2Monopole K Δ F0 =
      (K : ℝ) * (K - 1) * F0 ^ 2 / Δ := by
  rw [mullerMonopoleOpt_eq K Δ F0 hΔ, mp2Monopole_eq]
  ring

theorem monopole_gap_zero_at_K1 (Δ F0 : ℝ) (hΔ : 0 < Δ) :
    mullerMonopoleOpt 1 Δ F0 - mp2Monopole 1 Δ F0 = 0 := by
  rw [monopole_muller_minus_mp2 1 Δ F0 hΔ]
  norm_num

theorem monopole_gap_pos_of_two_le (K : ℕ) (Δ F0 : ℝ) (hΔ : 0 < Δ) (hF0 : 0 < F0)
    (hK : 2 ≤ K) :
    0 < mullerMonopoleOpt K Δ F0 - mp2Monopole K Δ F0 := by
  rw [monopole_muller_minus_mp2 K Δ F0 hΔ]
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK₀ : (0 : ℝ) < K := by linarith
  have hK₁ : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  positivity

theorem monopole_mp2_ratio (K : ℕ) (Δ F0 : ℝ) (hΔ : 0 < Δ) (hF0 : 0 < F0)
    (hK : 1 ≤ K) :
    mp2Monopole K Δ F0 / mullerMonopoleOpt K Δ F0 = 2 * (K : ℝ) - 1 := by
  rw [mp2Monopole_eq, mullerMonopoleOpt_eq K Δ F0 hΔ]
  have hKn : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  field_simp [ne_of_gt hKn, ne_of_gt hΔ, ne_of_gt hF0]

end Monopole

section Resolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Completing the square about the exact solution preserves the
cross term for arbitrary trial vectors. -/
theorem resolvent_identity (L : E →ₗ[ℝ] E) (K T_exact T0 : E)
    (hL : ∀ x y, ⟪x, L y⟫_ℝ = ⟪L x, y⟫_ℝ) (hsol : L T_exact = K) :
    let R := K - L T0
    ⟪K, T_exact⟫_ℝ =
      2 * ⟪K, T0⟫_ℝ - ⟪T0, L T0⟫_ℝ + ⟪R, T_exact - T0⟫_ℝ ∧
      L (T_exact - T0) = R := by
  dsimp
  have hcross : ⟪L T0, T_exact⟫_ℝ = ⟪K, T0⟫_ℝ := by
    rw [← hL, hsol, real_inner_comm K T0]
  constructor
  · rw [inner_sub_left, inner_sub_right, inner_sub_right, hcross,
      real_inner_comm T0 (L T0)]
    ring
  · rw [map_sub, hsol]

theorem resolvent_residual_upper (L : E →ₗ[ℝ] E) (K T_exact T0 : E)
    (Δ : ℝ) (hΔ : 0 < Δ) (hL : ∀ x y, ⟪x, L y⟫_ℝ = ⟪L x, y⟫_ℝ)
    (hcoercive : ∀ x, 2 * Δ * ⟪x, x⟫_ℝ ≤ ⟪x, L x⟫_ℝ) (hsol : L T_exact = K) :
    let R := K - L T0
    ⟪K, T_exact⟫_ℝ ≤ 2 * ⟪K, T0⟫_ℝ - ⟪T0, L T0⟫_ℝ + ⟪R, R⟫_ℝ / (2 * Δ) := by
  let R := K - L T0
  let d := T_exact - T0
  let c := 2 * Δ
  have hc : 0 < c := by dsimp [c]; positivity
  have h := resolvent_identity L K T_exact T0 hL hsol
  change _ = _ + ⟪R, d⟫_ℝ ∧ L d = R at h
  have hcd : c * ⟪d, d⟫_ℝ ≤ ⟪R, d⟫_ℝ := by
    rw [real_inner_comm d R, ← h.2]
    exact hcoercive d
  have hs := real_inner_self_nonneg (x := R - c • d)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm R d] at hs
  have hbound : ⟪R, d⟫_ℝ ≤ ⟪R, R⟫_ℝ / c :=
    (le_div_iff₀ hc).2 (by nlinarith only [hs, mul_le_mul_of_nonneg_left hcd hc.le])
  change ⟪K, T_exact⟫_ℝ ≤ _ + ⟪R, R⟫_ℝ / c
  rw [h.1]
  exact add_le_add_right hbound _

theorem resolvent_muller_lower (L : E →ₗ[ℝ] E) (K T_exact T0 : E)
    (Δ : ℝ) (hΔ : 0 < Δ) (hL : ∀ x y, ⟪x, L y⟫_ℝ = ⟪L x, y⟫_ℝ)
    (hcoercive : ∀ x, 2 * Δ * ⟪x, x⟫_ℝ ≤ ⟪x, L x⟫_ℝ) (hsol : L T_exact = K) (l : ℕ) :
    let R := K - L T0;
    -(2 * (l : ℝ) + 1) * (2 * ⟪K, T0⟫_ℝ - ⟪T0, L T0⟫_ℝ + ⟪R, R⟫_ℝ / (2 * Δ)) ≤
      -(2 * (l : ℝ) + 1) * ⟪K, T_exact⟫_ℝ := by
  exact mul_le_mul_of_nonpos_left
    (resolvent_residual_upper L K T_exact T0 Δ hΔ hL hcoercive hsol)
    (neg_nonpos.mpr (by positivity))

end Resolvent

section Sylvester

variable {ι : Type*} [Fintype ι]

noncomputable def sylvesterSolution (d : ι → ℝ) (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => K a b / (d a + d b)

noncomputable def sylvesterEnergy (d : ι → ℝ) (K X : Matrix ι ι ℝ) : ℝ :=
  ∑ a, ∑ b, ((d a + d b) * (X a b) ^ 2 - 2 * K a b * X a b)

theorem sylvester_equation [DecidableEq ι] (d : ι → ℝ) (hd : ∀ a, 0 < d a)
    (K : Matrix ι ι ℝ) :
    Matrix.diagonal d * sylvesterSolution d K + sylvesterSolution d K * Matrix.diagonal d = K := by
  ext a b
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, sylvesterSolution,
    Matrix.of_apply]
  rw [mul_comm (d a), ← mul_add, div_mul_cancel₀ _ (ne_of_gt (add_pos (hd a) (hd b)))]

theorem sylvester_minimum (d : ι → ℝ) (hd : ∀ a, 0 < d a) (K : Matrix ι ι ℝ) :
    sylvesterEnergy d K (sylvesterSolution d K) = -(∑ a, ∑ b, (K a b) ^ 2 / (d a + d b)) ∧
      ∀ X : Matrix ι ι ℝ,
        -(∑ a, ∑ b, (K a b) ^ 2 / (d a + d b)) ≤ sylvesterEnergy d K X := by
  have hsq (X : Matrix ι ι ℝ) :
      sylvesterEnergy d K X =
        -(∑ a, ∑ b, (K a b) ^ 2 / (d a + d b)) +
          ∑ a, ∑ b, (d a + d b) * (X a b - sylvesterSolution d K a b) ^ 2 := by
    unfold sylvesterEnergy
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simpa only [neg_div, sylvesterSolution, Matrix.of_apply] using
      quadratic_sq (d a + d b) (K a b) (X a b) (ne_of_gt (add_pos (hd a) (hd b)))
  constructor
  · rw [hsq]
    simp
  · intro X
    rw [hsq]
    apply le_add_of_nonneg_right
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (add_pos (hd a) (hd b)).le (sq_nonneg _)

/-- The exact solution preserves positive semidefiniteness. Its quadratic
form is the integral of the source quadratic form at the vector with
components `exp (-d a * t) * x a`. -/
theorem sylvester_posSemidef (d : ι → ℝ) (hd : ∀ a, 0 < d a)
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) :
    (sylvesterSolution d K).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hK ⊢
  refine ⟨?_, fun x => ?_⟩
  · apply Matrix.IsHermitian.ext
    intro a b
    change star (K b a / (d b + d a)) = K a b / (d a + d b)
    have h := hK.1.apply a b
    simpa only [star_trivial, add_comm (d b) (d a)] using
      congrArg (fun k : ℝ => k / (d b + d a)) (show K b a = K a b by simpa using h)
  · let term (a b : ι) (t : ℝ) :=
      (x a * K a b * x b) * Real.exp (-(d a + d b) * t)
    have hint (a b : ι) : IntegrableOn (term a b) (Set.Ioi (0 : ℝ)) := by
      exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (add_pos (hd a) (hd b))) 0).const_mul _
    have hterm (a b : ι) :
        (∫ t in Set.Ioi (0 : ℝ), term a b t) = x a * sylvesterSolution d K a b * x b := by
      simp only [term, integral_const_mul,
        integral_exp_mul_Ioi (neg_neg_of_pos (add_pos (hd a) (hd b))),
        mul_zero, Real.exp_zero, neg_div_neg_eq, sylvesterSolution, Matrix.of_apply]
      ring
    have hs (t : ℝ) :
        0 ≤ ∑ a, ∑ b, term a b t := by
      let y (a : ι) := Real.exp (-d a * t) * x a
      have h := hK.2 y
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp [term, y]
      rw [show -(d a + d b) * t = -d a * t + -d b * t by ring, Real.exp_add]
      ring
    have h : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), ∑ a, ∑ b, term a b t :=
      setIntegral_nonneg measurableSet_Ioi (fun t _ => hs t)
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint a b))] at h
    simp_rw [integral_finsetSum _ (fun b _ => hint _ b), hterm] at h
    simpa only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h

end Sylvester

section Centrifugal

theorem centrifugal_comparison (nmax l : ℕ) (hn : 1 ≤ nmax)
    (hl : 2 * nmax ^ 2 ≤ l * (l + 1)) (r : ℝ) (hr : 0 < r) :
    (l : ℝ) * (l + 1) / (4 * r ^ 2) ≤
      (l : ℝ) * (l + 1) / (2 * r ^ 2) - 1 / r + 1 / (2 * (nmax : ℝ) ^ 2) := by
  let a : ℝ := (l : ℝ) * (l + 1)
  let b : ℝ := (nmax : ℝ) ^ 2
  have hb : 0 < b := by
    have hn' : (0 : ℝ) < nmax := by exact_mod_cast (show 0 < nmax by omega)
    dsimp [b]
    positivity
  have hab : 2 * b ≤ a := by
    dsimp [a, b]
    exact_mod_cast hl
  have hsq : 0 ≤ 2 * b / (4 * r ^ 2) - 1 / r + 1 / (2 * b) := by
    rw [show 2 * b / (4 * r ^ 2) - 1 / r + 1 / (2 * b) =
        (b - r) ^ 2 / (2 * b * r ^ 2) by
      field_simp [ne_of_gt hr, ne_of_gt hb]
      ring]
    positivity
  have hdiv := div_le_div_of_nonneg_right hab (show 0 ≤ 4 * r ^ 2 by positivity)
  change a / (4 * r ^ 2) ≤ a / (2 * r ^ 2) - 1 / r + 1 / (2 * b)
  rw [show a / (2 * r ^ 2) = 2 * (a / (4 * r ^ 2)) by ring]
  linarith

private theorem inverse_fourth_le_cube_diff (x : ℝ) (hx : 0 < x) :
    1 / (x + 1) ^ 4 ≤ 1 / (3 * x ^ 3) - 1 / (3 * (x + 1) ^ 3) := by
  have hp : 0 < x + 1 := by positivity
  rw [← sub_nonneg, show 1 / (3 * x ^ 3) - 1 / (3 * (x + 1) ^ 3) - 1 / (x + 1) ^ 4 =
      (6 * x ^ 2 + 4 * x + 1) / (3 * x ^ 3 * (x + 1) ^ 4) by
    field_simp [ne_of_gt hx, ne_of_gt hp]
    ring]
  positivity

/-- The finite inverse-fourth sum is bounded by the inverse-cube
difference at its endpoints. -/
theorem high_l_telescoping (L N : ℕ) (hL : 1 ≤ L) (hN : L ≤ N) :
    (∑ l ∈ Finset.Ioc L N, 1 / (l : ℝ) ^ 4) ≤
      1 / (3 * (L : ℝ) ^ 3) - 1 / (3 * (N : ℝ) ^ 3) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn]
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    push_cast
    linarith only [ih, inverse_fourth_le_cube_diff (n : ℝ) hn']

theorem high_l_sum_bound (L N : ℕ) (hL : 1 ≤ L) :
    (∑ l ∈ Finset.Ioc L N, 1 / (l : ℝ) ^ 4) ≤ 1 / (3 * (L : ℝ) ^ 3) := by
  by_cases hN : L ≤ N
  · exact (high_l_telescoping L N hL hN).trans (sub_le_self _ (by positivity))
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

end Centrifugal

section Hydrogenic

/-- Radial types in the hydrogenic `n ≤ 2` shell. The magnetic labels
enter the angular factors separately. -/
inductive RadialOrbital where
  | oneS | twoS | twoP

open RadialOrbital

/-- Terms of the polynomial in the reduced hydrogenic orbital `u(r)`,
before multiplying by the normalization and exponential. -/
def radialPolynomial : RadialOrbital → List (ℕ × ℚ)
  | oneS => [(1, 1)]
  | twoS => [(1, 2), (2, -1)]
  | twoP => [(2, 1)]

def radialDecay : RadialOrbital → ℚ
  | oneS => 1
  | twoS | twoP => 1 / 2

def radialNormSq : RadialOrbital → ℚ
  | oneS => 4
  | twoS => 1 / 8
  | twoP => 1 / 24

/-- Exact monomial moment on the triangle `r < s` for powers `p,q`
and multipole `k`, with `k + 1 ≤ q` and positive rates `a,b`.
The finite sum uses the exponential antiderivative for the inner moment. -/
def slaterTriangle (p q : ℕ) (a b : ℚ) (k : ℕ) : ℚ :=
  let m := p + k
  let n := q - (k + 1)
  (m.factorial : ℚ) / a ^ (m + 1) *
    ((n.factorial : ℚ) / b ^ (n + 1) -
      (((List.range (m + 1)).map fun j =>
        ((n + j).factorial : ℚ) / (j.factorial : ℚ) *
          a ^ j / (a + b) ^ (n + j + 1)).sum))

private def radialProduct (a b : RadialOrbital) : List (ℕ × ℚ) :=
  (radialPolynomial a).flatMap fun p => (radialPolynomial b).map fun q =>
    (p.1 + q.1, p.2 * q.2)

private def slaterReduced (a b c d : RadialOrbital) (k : ℕ) : ℚ :=
  let α := radialDecay a + radialDecay b
  let β := radialDecay c + radialDecay d
  ((radialProduct a b).map fun p =>
    ((radialProduct c d).map fun q =>
      p.2 * q.2 * (slaterTriangle p.1 q.1 α β k + slaterTriangle q.1 p.1 β α k)).sum).sum

/-- Slater direct integral in the angularly allowed channels where the
monomial moments have nonnegative outer exponents. -/
def slaterDirect (a b : RadialOrbital) (k : ℕ) : ℚ :=
  radialNormSq a * radialNormSq b * slaterReduced a a b b k

/-- Slater exchange integral for the corresponding angularly allowed channels. -/
def slaterExchange (a b : RadialOrbital) (k : ℕ) : ℚ :=
  radialNormSq a * radialNormSq b * slaterReduced a b a b k

theorem hydrogenic_slater_condon_table :
    slaterDirect oneS oneS 0 = 5 / 8 ∧
    slaterDirect oneS twoS 0 = 17 / 81 ∧
    slaterExchange oneS twoS 0 = 16 / 729 ∧
    slaterDirect oneS twoP 0 = 59 / 243 ∧
    slaterExchange oneS twoP 1 = 112 / 2187 ∧
    slaterDirect twoS twoS 0 = 77 / 512 ∧
    slaterDirect twoS twoP 0 = 83 / 512 ∧
    slaterExchange twoS twoP 1 = 45 / 512 ∧
    slaterDirect twoP twoP 0 = 93 / 512 ∧
    slaterDirect twoP twoP 2 = 45 / 512 := by
  decide +kernel

/-- Direct angular coefficients for the three real Cartesian `2p` orbitals. -/
private noncomputable def pDirect (f0 f2 : ℝ) (m n : Fin 3) : ℝ :=
  f0 + (if m = n then 4 else -2) * f2 / 25

/-- Exchange angular coefficients in the same basis. -/
private noncomputable def pExchange (f0 f2 : ℝ) (m n : Fin 3) : ℝ :=
  if m = n then pDirect f0 f2 m n else 3 * f2 / 25

private theorem p_direct_sum (f0 f2 : ℝ) :
    (∑ m, ∑ n, pDirect f0 f2 m n) = 9 * f0 := by
  simp [Fin.sum_univ_succ, pDirect]
  ring

private theorem p_exchange_sum (f0 f2 : ℝ) :
    (∑ m, ∑ n, pExchange f0 f2 m n) = 3 * f0 + 6 * f2 / 5 := by
  simp [Fin.sum_univ_succ, pExchange, pDirect]
  ring

/-- First-order Müller energy with a filled `1s` core. The occupations
`x` and `y` are per spin orbital in the `2s` and `2p` subshells. The
`2p` terms sum over the ordered magnetic pairs. -/
noncomputable def mullerN2Core (x y : ℝ) : ℝ :=
  (slaterDirect oneS oneS 0 : ℝ) +
    2 * (slaterDirect twoS twoS 0 : ℝ) * x ^ 2 +
    12 * (slaterDirect twoS twoP 0 : ℝ) * x * y +
    2 * (∑ m, ∑ n, pDirect (slaterDirect twoP twoP 0) (slaterDirect twoP twoP 2) m n) * y ^ 2 +
    (4 * (slaterDirect oneS twoS 0 : ℝ) - (slaterDirect twoS twoS 0 : ℝ)) * x +
    (12 * (slaterDirect oneS twoP 0 : ℝ) -
      ∑ m, ∑ n, pExchange (slaterDirect twoP twoP 0) (slaterDirect twoP twoP 2) m n) * y -
    2 * (slaterExchange twoS twoP 1 : ℝ) * Real.sqrt (x * y) -
    2 * (slaterExchange oneS twoS 0 : ℝ) * Real.sqrt x -
    2 * (slaterExchange oneS twoP 1 : ℝ) * Real.sqrt y

theorem mullerN2Core_eq (x y : ℝ) :
    mullerN2Core x y = 5 / 8 + 77 / 256 * x ^ 2 + 249 / 128 * x * y +
      837 / 256 * y ^ 2 + 28579 / 41472 * x + 93859 / 41472 * y -
      45 / 256 * Real.sqrt (x * y) - 32 / 729 * Real.sqrt x - 224 / 2187 * Real.sqrt y := by
  obtain ⟨hss, hst, gst, hsp, gsp, htt, htp, gtp, hpp, hpp₂⟩ := hydrogenic_slater_condon_table
  unfold mullerN2Core
  rw [p_direct_sum, p_exchange_sum, hss, hst, gst, hsp, gsp, htt, htp, gtp, hpp, hpp₂]
  push_cast
  ring

/-- Spin-summed Coulomb expectation of the filled `1s² 2s² 2p⁶`
determinant. The final sum is over the ordered `2p` pairs. -/
noncomputable def neonFirstOrderEnergy : ℝ :=
  (slaterDirect oneS oneS 0 : ℝ) + (slaterDirect twoS twoS 0 : ℝ) +
    (4 * (slaterDirect oneS twoS 0 : ℝ) - 2 * (slaterExchange oneS twoS 0 : ℝ)) +
    (12 * (slaterDirect oneS twoP 0 : ℝ) - 2 * (slaterExchange oneS twoP 1 : ℝ)) +
    (12 * (slaterDirect twoS twoP 0 : ℝ) - 2 * (slaterExchange twoS twoP 1 : ℝ)) +
    ∑ m, ∑ n, (2 * pDirect (slaterDirect twoP twoP 0) (slaterDirect twoP twoP 2) m n -
      pExchange (slaterDirect twoP twoP 0) (slaterDirect twoP twoP 2) m n)

theorem neon_closed_shell_agrees : neonFirstOrderEnergy = mullerN2Core 1 1 := by
  unfold neonFirstOrderEnergy mullerN2Core
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Real.sqrt_one, mul_one, one_pow]
  ring

theorem neon_first_order_energy_exact : neonFirstOrderEnergy = 2455271 / 279936 := by
  rw [neon_closed_shell_agrees, mullerN2Core_eq]
  norm_num

theorem neon_zeroth_order_energy_exact :
    (2 : ℝ) * (-1 / 2) + 2 * (-1 / 8) + 6 * (-1 / 8) = -2 := by
  norm_num

noncomputable def liFCI2s : ℝ :=
  (slaterDirect oneS oneS 0 : ℝ) +
    (2 * (slaterDirect oneS twoS 0 : ℝ) - (slaterExchange oneS twoS 0 : ℝ))

noncomputable def liFCI2p : ℝ :=
  (slaterDirect oneS oneS 0 : ℝ) +
    (2 * (slaterDirect oneS twoP 0 : ℝ) - (slaterExchange oneS twoP 1 : ℝ) / 3)

theorem li_fci_levels_exact : liFCI2s = 5965 / 5832 ∧ liFCI2p = 57397 / 52488 := by
  obtain ⟨hss, hst, gst, hsp, gsp, _⟩ := hydrogenic_slater_condon_table
  unfold liFCI2s liFCI2p
  rw [hss, hst, gst, hsp, gsp]
  norm_num

/-- The spatial label is `none` for `2s` and `some m` for `2p_m`.
The last index distinguishes the two physical spins. -/
abbrev LiSpinOrbital := Option (Fin 3) × Fin 2

private noncomputable def liCoreInteraction : Option (Fin 3) → Option (Fin 3) → ℝ
  | none, none => 2 * (slaterDirect oneS twoS 0 : ℝ) - (slaterExchange oneS twoS 0 : ℝ)
  | some m, some n => if m = n then
      2 * (slaterDirect oneS twoP 0 : ℝ) - (slaterExchange oneS twoP 1 : ℝ) / 3 else 0
  | _, _ => 0

/-- One-valence-electron Hamiltonian over the filled `1s` core. The
core contraction conserves spin, and angular orthogonality gives the
spatial selection rules in `liCoreInteraction`. -/
noncomputable def liFCIHamiltonian : Matrix LiSpinOrbital LiSpinOrbital ℝ :=
  Matrix.of fun a b =>
    (if a = b then (slaterDirect oneS oneS 0 : ℝ) else 0) +
      if a.2 = b.2 then liCoreInteraction a.1 b.1 else 0

noncomputable def liFCIDiagonal : LiSpinOrbital → ℝ
  | (none, _) => liFCI2s
  | (some _, _) => liFCI2p

theorem li_fci_hamiltonian_diagonal : liFCIHamiltonian = Matrix.diagonal liFCIDiagonal := by
  ext a b
  rcases a with ⟨a, σ⟩
  rcases b with ⟨b, τ⟩
  by_cases hs : σ = τ
  · subst τ
    cases a <;> cases b <;>
      simp [liFCIHamiltonian, liFCIDiagonal, liCoreInteraction, Matrix.diagonal_apply,
        liFCI2s, liFCI2p]
    split <;> simp_all
  · simp [liFCIHamiltonian, hs]

noncomputable def liFCIEnergy : ℝ := min liFCI2s liFCI2p

theorem li_fci_energy_exact : liFCIEnergy = 5965 / 5832 := by
  rw [liFCIEnergy, li_fci_levels_exact.1, li_fci_levels_exact.2, min_eq_left (by norm_num)]

/-- The exact lower level is attained and bounds every normalized
Rayleigh quotient of the active-space diagonal Hamiltonian. -/
theorem li_fci_ground_energy :
    IsLeast {e : ℝ | ∃ v : LiSpinOrbital → ℝ,
      (∑ a, (v a) ^ 2) = 1 ∧ e = v ⬝ᵥ (liFCIHamiltonian *ᵥ v)} liFCIEnergy := by
  classical
  have hform (v : LiSpinOrbital → ℝ) :
      v ⬝ᵥ (liFCIHamiltonian *ᵥ v) = ∑ a, liFCIDiagonal a * (v a) ^ 2 := by
    simp only [li_fci_hamiltonian_diagonal, dotProduct, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [hform]
  have hmin : liFCIEnergy = liFCI2s := li_fci_energy_exact.trans li_fci_levels_exact.1.symm
  refine ⟨⟨fun a => if a = (none, 0) then 1 else 0, ?_, ?_⟩, ?_⟩
  · simp [apply_ite (fun x : ℝ => x ^ 2)]
  · simpa [apply_ite (fun x : ℝ => x ^ 2), mul_ite, liFCIDiagonal] using hmin
  · rintro e ⟨v, hv, rfl⟩
    calc
      liFCIEnergy = ∑ a, liFCIEnergy * (v a) ^ 2 := by rw [← Finset.mul_sum, hv, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right
          (by rcases a with ⟨a, σ⟩
              cases a with
              | none => exact min_le_left _ _
              | some _ => exact min_le_right _ _)
          (sq_nonneg _)

/-- An admissible, rational occupation pair with a rational upper
certificate strictly below the first-order FCI energy. -/
theorem li_muller_strictly_below_fci :
    let x : ℝ := 1 / 3
    let y : ℝ := 1 / 18
    x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧ 2 * x + 6 * y = 1 ∧
      mullerN2Core x y ≤ 69746161 / 70543872 ∧ mullerN2Core x y < liFCIEnergy := by
  dsimp only
  have hsx : (4 / 7 : ℝ) ≤ Real.sqrt (1 / 3) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsy : (2 / 9 : ℝ) ≤ Real.sqrt (1 / 18) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsxy : (2 / 15 : ℝ) ≤ Real.sqrt ((1 / 3) * (1 / 18)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hu : mullerN2Core (1 / 3) (1 / 18) ≤ 69746161 / 70543872 := by
    rw [mullerN2Core_eq]
    linarith only [hsx, hsy, hsxy]
  refine ⟨by norm_num, by norm_num, by norm_num, hu, hu.trans_lt ?_⟩
  rw [li_fci_energy_exact]
  norm_num

end Hydrogenic

end MullerQ2ShellMechanism
