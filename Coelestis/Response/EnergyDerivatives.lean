import Coelestis.Response.Polarizability
import QM.Finite.Gibbs

/-!
# RS-04 · Properties as energy derivatives: finite-field dipole and polarizability (proof)

Proofs of the statements in `CoelestisStatements/Response/EnergyDerivatives.lean`, under the same
names; definitions and the setting are documented there. Definitions reused: RS-02's
`IsSimpleGround`, `dipoleCoupling`, `sosPolarizability`, `secondOrderFieldEnergy`,
`IsStaticPolarizability`; fqchem's `quadraticShift` (QM-06); lean_dft's `QM.Finite.groundEnergy`
and `QM.Finite.groundEnergy_eq`; Mathlib's spectral theorem (`Matrix.IsHermitian.eigenvectorBasis`).

Proof sketch (no eigenvector branch and no analytic perturbation theory is needed):
1. Variational characterization of lean_dft's ground energy for a Hermitian `H` (public lemmas
   `groundEnergy_mul_le`, `le_groundEnergy_of_forall`): `E₀ ‖v‖² ≤ Re⟨v|H|v⟩` for every `v`, and
   any `c` with `c ‖v‖² ≤ Re⟨v|H|v⟩` for all `v` is at most `E₀`.
2. For `H = diagonal e + V` with `V` Hermitian, gap `Δ ≤ e n − e g` and `K = Σ_ij |V_ij|`,
   `4K ≤ Δ`, write `Re⟨v|H|v⟩ − (e g + V_gg)‖v‖²` as
   `Σ_{n≠g} [(e n − e g)|v_n|² + 2 Re(v̄_g V_gn v_n)]` plus a block term bounded by
   `2K Σ_{n≠g}|v_n|²`.
   Completing the square in each `v_n` gives the lower bound
   `E₀ ≥ e g + V_gg + E⁽²⁾ − 4K|E⁽²⁾|/Δ`; the trial vector `v = |g⟩ − Σ_{n≠g} V_ng/(e n − e g) |n⟩`
   gives the upper bound `E₀ ≤ e g + V_gg + E⁽²⁾ + (2K|E⁽²⁾| + E⁽²⁾²)/Δ` (public lemma
   `abs_groundEnergy_sub_le` combines them), where `E⁽²⁾` is fqchem's `quadraticShift`.
3. For `V = V(F)`: `K = O(‖F‖)`, `V_gg = −d·F`, and `E⁽²⁾ = −½ Fᵀ α^SOS F = O(‖F‖²)` by RS-02.1,
   so the error is `O(‖F‖³)` (RS-04.2). With `E₀(0) = e g` (RS-04.1) this gives the Fréchet
   derivative (RS-04.3, RS-04.4) and, by composing the remainder with `h ↦ h • X`, the
   finite-difference limits (RS-04.5, RS-04.6; the polarization identity uses the symmetry of
   `α^SOS`, RS-02.2).
4. If also `E₀(F) = E₀(0) − d·F − ½ Fᵀ α F + o(‖F‖²)`, subtracting the two expansions along
   `F = tX` gives `t a + t² b = o(t²)`, hence `Xᵀ α X = Xᵀ α^SOS X` for all `X`; with RS-02.1 and
   RS-02.3 this is the equivalence (RS-04.7, RS-04.8).

Catalogue id RS-04 (propositions RS-04.1–RS-04.8).
-/

namespace Coelestis.Response

open Matrix FQChem.StatePrep.PerturbationTheory Filter Asymptotics
open scoped Topology

/-- The Hamiltonian in the static field `F`, in the eigenbasis of `H₀`:
`H(F) = diagonal e − Σ_a F_a μ_a`. -/
noncomputable def fieldHamiltonian {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun n => (e n : ℂ)) + dipoleCoupling μ F

/-- The exact ground-state energy in the field `F`: the lowest eigenvalue of `H(F)`, lean_dft's
`QM.Finite.groundEnergy` (infimum of the real spectrum). -/
noncomputable def fieldGroundEnergy {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) : ℝ :=
  QM.Finite.groundEnergy (fieldHamiltonian e μ F)

/-- The permanent dipole moment of level `g`, `d_a = Re ⟨g|μ_a|g⟩`. -/
def permanentDipole {ι κ : Type*} (μ : κ → Matrix ι ι ℂ) (g : ι) : κ → ℝ :=
  fun a => (μ a g g).re

/-- `α` is the polarizability as an energy derivative: a symmetric matrix such that, for some
linear coefficient `d`, `E₀(F) = E₀(0) − d·F − ½ Fᵀ α F + o(‖F‖²)` as `F → 0`. -/
def IsFieldPolarizability {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (α : Matrix κ κ ℝ) : Prop :=
  α.IsSymm ∧ ∃ d : κ → ℝ,
    (fun F => fieldGroundEnergy e μ F -
      (fieldGroundEnergy e μ 0 - d ⬝ᵥ F - (1 / 2) * (F ⬝ᵥ α *ᵥ F))) =o[𝓝 0] fun F => ‖F‖ ^ 2

/-! ### Variational characterization of the lowest eigenvalue -/

section Variational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma qf_eigen (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ H *ᵥ v).re =
      ∑ k, hH.eigenvalues k * ‖inner ℂ (hH.eigenvectorBasis k) (WithLp.toLp 2 v)‖ ^ 2 := by
  set b := hH.eigenvectorBasis
  set x : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have h1 : star v ⬝ᵥ H *ᵥ v = inner ℂ x (WithLp.toLp 2 (H *ᵥ v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h2 : ∀ k, inner ℂ (b k) (WithLp.toLp 2 (H *ᵥ v) : EuclideanSpace ℂ ι) =
      (hH.eigenvalues k : ℂ) * inner ℂ (b k) x := by
    intro k
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [x]
    have hs : star (b k).ofLp ᵥ* H = star (H *ᵥ (b k).ofLp) := by rw [star_mulVec, hH.eq]
    rw [dotProduct_comm, dotProduct_mulVec, hs, hH.mulVec_eigenvectorBasis, star_smul,
      smul_dotProduct, dotProduct_comm]
    simp [RCLike.real_smul_eq_coe_smul (K := ℂ), b]
  rw [h1, ← b.sum_inner_mul_inner x, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h2, ← inner_conj_symm x (b k)]
  rw [mul_left_comm, Complex.conj_mul']
  simp [← Complex.ofReal_pow]

private lemma normSq_sum_eq (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (v : ι → ℂ) :
    ∑ i, Complex.normSq (v i) =
      ∑ k, ‖inner ℂ (hH.eigenvectorBasis k) (WithLp.toLp 2 v)‖ ^ 2 := by
  rw [hH.eigenvectorBasis.sum_sq_norm_inner_right, EuclideanSpace.norm_sq_eq]
  simp [Complex.sq_norm]

/-- Variational lower bound: for a Hermitian `H`, `E₀ · Σ_i |v_i|² ≤ Re⟨v|H|v⟩` for every vector
`v`, where `E₀` is lean_dft's `groundEnergy` (lowest eigenvalue). -/
lemma groundEnergy_mul_le (H : Matrix ι ι ℂ) (hH : H.IsHermitian) [Nonempty ι] (v : ι → ℂ) :
    QM.Finite.groundEnergy H * ∑ i, Complex.normSq (v i) ≤ (star v ⬝ᵥ H *ᵥ v).re := by
  rw [qf_eigen H hH, normSq_sum_eq H hH, Finset.mul_sum, QM.Finite.groundEnergy_eq hH]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

/-- Converse variational bound: if `c · Σ_i |v_i|² ≤ Re⟨v|H|v⟩` for every `v`, then `c` is at most
the lowest eigenvalue of the Hermitian matrix `H`. -/
lemma le_groundEnergy_of_forall (H : Matrix ι ι ℂ) (hH : H.IsHermitian) [Nonempty ι] (c : ℝ)
    (h : ∀ v : ι → ℂ, c * ∑ i, Complex.normSq (v i) ≤ (star v ⬝ᵥ H *ᵥ v).re) :
    c ≤ QM.Finite.groundEnergy H := by
  rw [QM.Finite.groundEnergy_eq hH]
  refine Finset.le_inf' _ _ fun k _ => ?_
  have := h (WithLp.ofLp (hH.eigenvectorBasis k))
  rw [hH.eigenvalues_eq k]
  have hn : ∑ i, Complex.normSq ((WithLp.ofLp (hH.eigenvectorBasis k)) i) = 1 := by
    have := hH.eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at this
    have h2 := congrArg (· ^ 2) this
    simp only at h2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    simpa [Complex.sq_norm] using h2
  rw [hn, mul_one] at this
  simpa using this

private lemma qf_diag_add (e : ι → ℝ) (V : Matrix ι ι ℂ) (v : ι → ℂ) :
    (star v ⬝ᵥ (diagonal (fun n => (e n : ℂ)) + V) *ᵥ v).re =
      ∑ i, e i * Complex.normSq (v i) + (∑ i, ∑ j, star (v i) * V i j * v j).re := by
  rw [add_mulVec, dotProduct_add, Complex.add_re]
  congr 1
  · simp only [dotProduct, mulVec_diagonal, Complex.re_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, Complex.normSq_apply]; ring
  · simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma sum_sum_split {M : Type*} [AddCommMonoid M] (f : ι → ι → M) (g : ι) :
    ∑ i, ∑ j, f i j = f g g + ∑ n ∈ Finset.univ.erase g, (f g n + f n g) +
      ∑ i ∈ Finset.univ.erase g, ∑ j ∈ Finset.univ.erase g, f i j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
  have : ∀ i, ∑ j, f i j = f i g + ∑ j ∈ Finset.univ.erase g, f i j := fun i =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ g)).symm
  simp only [this, Finset.sum_add_distrib]
  abel

/-- The decomposition of the energy functional around the reference level `g`. -/
private lemma qf_decomp (e : ι → ℝ) (V : Matrix ι ι ℂ) (hV : V.IsHermitian) (g : ι)
    (v : ι → ℂ) :
    (star v ⬝ᵥ (diagonal (fun n => (e n : ℂ)) + V) *ᵥ v).re =
      (e g + (V g g).re) * ∑ i, Complex.normSq (v i) +
      ∑ n ∈ Finset.univ.erase g, ((e n - e g) * Complex.normSq (v n) +
        2 * (star (v g) * V g n * v n).re) +
      ((∑ i ∈ Finset.univ.erase g, ∑ j ∈ Finset.univ.erase g, star (v i) * V i j * v j).re -
        (V g g).re * ∑ n ∈ Finset.univ.erase g, Complex.normSq (v n)) := by
  rw [qf_diag_add, sum_sum_split, Complex.add_re, Complex.add_re, Complex.re_sum]
  have hgg : (star (v g) * V g g * v g).re = (V g g).re * Complex.normSq (v g) := by
    have : (V g g).im = 0 := by
      have := congrFun (congrFun hV g) g
      rw [conjTranspose_apply] at this
      exact Complex.conj_eq_iff_im.mp this
    rw [Complex.normSq_apply]; simp [Complex.mul_re, Complex.mul_im, this]; ring
  have hcross : ∀ n, (star (v n) * V n g * v g).re = (star (v g) * V g n * v n).re := by
    intro n
    have h : V n g = star (V g n) := by
      have := congrFun (congrFun hV n) g
      rw [conjTranspose_apply] at this
      exact this.symm
    rw [h]
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [hgg]
  simp only [Complex.add_re, hcross]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ g)]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, sub_mul, mul_add]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, add_mul,
    Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.sum_add_distrib, add_mul]
  ring

omit [DecidableEq ι] in
/-- The excited-block term is bounded by `K Σ_{n∈S} |v_n|²`. -/
private lemma block_bound (V : Matrix ι ι ℂ) (S : Finset ι) (v : ι → ℂ) :
    |(∑ i ∈ S, ∑ j ∈ S, star (v i) * V i j * v j).re| ≤
      (∑ i, ∑ j, ‖V i j‖) * ∑ n ∈ S, Complex.normSq (v n) := by
  set M := ∑ n ∈ S, Complex.normSq (v n)
  have hM : ∀ i ∈ S, ‖v i‖ ^ 2 ≤ M := fun i hi => by
    rw [Complex.sq_norm]
    exact Finset.single_le_sum (f := fun n => Complex.normSq (v n))
      (fun n _ => Complex.normSq_nonneg _) hi
  have hprod : ∀ i ∈ S, ∀ j ∈ S, ‖v i‖ * ‖v j‖ ≤ M := fun i hi j hj => by
    nlinarith [hM i hi, hM j hj, sq_nonneg (‖v i‖ - ‖v j‖)]
  calc |(∑ i ∈ S, ∑ j ∈ S, star (v i) * V i j * v j).re|
      ≤ ‖∑ i ∈ S, ∑ j ∈ S, star (v i) * V i j * v j‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖V i j‖ * M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [norm_mul, norm_mul, norm_star]
        nlinarith [hprod i hi j hj, norm_nonneg (V i j)]
    _ ≤ ∑ i, ∑ j, ‖V i j‖ * M := by
        refine (Finset.sum_le_sum fun i _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun i _ _ => Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _)
              (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun j _ _ => mul_nonneg (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    _ = _ := by rw [Finset.sum_mul]; simp only [Finset.sum_mul]

/-- Completing the square. -/
private lemma complete_square {A : ℝ} (hA : 0 < A) (x y : ℂ) :
    -(Complex.normSq y / A) ≤ A * Complex.normSq x + 2 * (y * x).re := by
  have h1 : |(y * x).re| ≤ ‖y‖ * ‖x‖ := (Complex.abs_re_le_norm _).trans (norm_mul _ _).le
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have : A * ‖x‖ ^ 2 + 2 * (y * x).re + ‖y‖ ^ 2 / A = (A * ‖x‖ - ‖y‖) ^ 2 / A +
      2 * (‖y‖ * ‖x‖ + (y * x).re) := by field_simp; ring
  have h2 := (abs_le.mp h1).1
  have h3 : 0 ≤ (A * ‖x‖ - ‖y‖) ^ 2 / A := by positivity
  linarith

/-- `−quadraticShift` as a sum of nonnegative terms. -/
private lemma quadraticShift_eq_neg (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) :
    quadraticShift e V g =
      -∑ n ∈ Finset.univ.erase g, Complex.normSq (V n g) / (e n - e g) := by
  rw [quadraticShift, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← neg_sub, div_neg]

private lemma lower_bound (e : ι → ℝ) (V : Matrix ι ι ℂ) (hV : V.IsHermitian) (g : ι) {Δ : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ n, n ≠ g → Δ ≤ e n - e g)
    (hK : 4 * ∑ i, ∑ j, ‖V i j‖ ≤ Δ) :
    e g + (V g g).re + quadraticShift e V g -
        4 * (∑ i, ∑ j, ‖V i j‖) * |quadraticShift e V g| / Δ ≤
      QM.Finite.groundEnergy (diagonal (fun n => (e n : ℂ)) + V) := by
  have : Nonempty ι := ⟨g⟩
  set K := ∑ i, ∑ j, ‖V i j‖ with hKdef
  set S := Finset.univ.erase g
  set S2 := ∑ n ∈ S, Complex.normSq (V n g) / (e n - e g) with hS2
  have hD : ∀ n ∈ S, Δ ≤ e n - e g := fun n hn => hgap n (Finset.ne_of_mem_erase hn)
  have hS2nn : 0 ≤ S2 := Finset.sum_nonneg fun n hn =>
    div_nonneg (Complex.normSq_nonneg _) (hΔ.le.trans (hD n hn))
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hq : quadraticShift e V g = -S2 := quadraticShift_eq_neg e V g
  rw [hq, abs_neg, abs_of_nonneg hS2nn]
  have hH : (diagonal (fun n => (e n : ℂ)) + V).IsHermitian := by
    refine IsHermitian.add ?_ hV
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
  apply le_groundEnergy_of_forall _ hH
  intro v
  rw [qf_decomp e V hV g v]
  set s := 2 * K / Δ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 / 2 := by rw [hs, div_le_iff₀ hΔ]; linarith
  set N := ∑ i, Complex.normSq (v i)
  set M := ∑ n ∈ S, Complex.normSq (v n)
  have hblock := (abs_le.mp (block_bound V S v)).1
  have hVgg : |(V g g).re| ≤ K := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (Finset.single_le_sum (f := fun j => ‖V g j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ g)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, ‖V i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ g)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hB : -(2 * K * M) ≤ (∑ i ∈ S, ∑ j ∈ S, star (v i) * V i j * v j).re - (V g g).re * M := by
    have := (abs_le.mp hVgg).2
    nlinarith
  -- term-by-term completion of the square
  have hterm : ∀ n ∈ S, -(Complex.normSq (v g) * (Complex.normSq (V n g) / (e n - e g))) / (1 - s)
      ≤ (e n - e g) * Complex.normSq (v n) + 2 * (star (v g) * V g n * v n).re
        - 2 * K * Complex.normSq (v n) := by
    intro n hn
    have hDn := hD n hn
    have hDpos : 0 < e n - e g := hΔ.trans_le hDn
    have hA : 0 < (1 - s) * (e n - e g) := by
      have : 0 < 1 - s := by linarith
      positivity
    have hcs := complete_square hA (v n) (star (v g) * V g n)
    have hnorm : Complex.normSq (star (v g) * V g n) =
        Complex.normSq (v g) * Complex.normSq (V n g) := by
      rw [Complex.normSq_mul]
      have h : V g n = star (V n g) := by
        have := congrFun (congrFun hV g) n
        rw [conjTranspose_apply] at this
        exact this.symm
      rw [h]; simp [Complex.normSq_conj]
    rw [hnorm] at hcs
    have h2K : 2 * K ≤ s * (e n - e g) := by
      rw [hs, div_mul_eq_mul_div, le_div_iff₀ hΔ]
      nlinarith
    have hx := Complex.normSq_nonneg (v n)
    have heq : -(Complex.normSq (v g) * (Complex.normSq (V n g) / (e n - e g))) / (1 - s) =
        -(Complex.normSq (v g) * Complex.normSq (V n g) / ((1 - s) * (e n - e g))) := by
      field_simp
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right h2K hx]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hneg : ∑ n ∈ S, -(Complex.normSq (v g) * (Complex.normSq (V n g) / (e n - e g))) / (1 - s)
      = -(Complex.normSq (v g) * S2) / (1 - s) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hneg] at hsum
  have hvg : Complex.normSq (v g) ≤ N :=
    Finset.single_le_sum (f := fun i => Complex.normSq (v i)) (fun _ _ => Complex.normSq_nonneg _)
      (Finset.mem_univ g)
  have h1s : 0 < 1 - s := by linarith
  have hfrac : -(Complex.normSq (v g) * S2) / (1 - s) ≥ -((1 + 2 * s) * N * S2) := by
    rw [ge_iff_le, le_div_iff₀ h1s]
    have : Complex.normSq (v g) * S2 ≤ N * S2 := mul_le_mul_of_nonneg_right hvg hS2nn
    have hN0 : 0 ≤ N * S2 := mul_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) hS2nn
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1),
      mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) hN0]
  have hs' : 4 * K * S2 / Δ = 2 * s * S2 := by rw [hs]; field_simp; ring
  rw [hs']
  nlinarith

private lemma upper_bound (e : ι → ℝ) (V : Matrix ι ι ℂ) (hV : V.IsHermitian) (g : ι) {Δ : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ n, n ≠ g → Δ ≤ e n - e g) :
    QM.Finite.groundEnergy (diagonal (fun n => (e n : ℂ)) + V) ≤
      e g + (V g g).re + quadraticShift e V g +
        (2 * (∑ i, ∑ j, ‖V i j‖) * |quadraticShift e V g| + quadraticShift e V g ^ 2) / Δ := by
  have : Nonempty ι := ⟨g⟩
  set K := ∑ i, ∑ j, ‖V i j‖ with hKdef
  set S := Finset.univ.erase g
  set S2 := ∑ n ∈ S, Complex.normSq (V n g) / (e n - e g) with hS2
  have hD : ∀ n ∈ S, Δ ≤ e n - e g := fun n hn => hgap n (Finset.ne_of_mem_erase hn)
  have hS2nn : 0 ≤ S2 := Finset.sum_nonneg fun n hn =>
    div_nonneg (Complex.normSq_nonneg _) (hΔ.le.trans (hD n hn))
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hq : quadraticShift e V g = -S2 := quadraticShift_eq_neg e V g
  rw [hq, abs_neg, abs_of_nonneg hS2nn, neg_sq]
  have hH : (diagonal (fun n => (e n : ℂ)) + V).IsHermitian := by
    refine IsHermitian.add ?_ hV
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
  set v : ι → ℂ := fun n => if n = g then 1 else -(V n g) / ((e n - e g : ℝ) : ℂ) with hvdef
  have hmain := groundEnergy_mul_le _ hH v
  rw [qf_decomp e V hV g v] at hmain
  set P := ∑ n ∈ S, Complex.normSq (V n g) / (e n - e g) ^ 2 with hP
  have hvg : v g = 1 := by simp [hvdef]
  have hvn : ∀ n ∈ S, v n = -(V n g) / ((e n - e g : ℝ) : ℂ) := fun n hn => by
    simp [hvdef, Finset.ne_of_mem_erase hn]
  have hM : ∑ n ∈ S, Complex.normSq (v n) = P := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hvn n hn, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_ofReal, sq]
  have hN : ∑ i, Complex.normSq (v i) = 1 + P := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), hvg, Complex.normSq_one, hM]
  have hT : ∑ n ∈ S, ((e n - e g) * Complex.normSq (v n) + 2 * (star (v g) * V g n * v n).re)
      = -S2 := by
    rw [hS2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hDpos : 0 < e n - e g := hΔ.trans_le (hD n hn)
    have h : V g n = star (V n g) := by
      have := congrFun (congrFun hV g) n
      rw [conjTranspose_apply] at this
      exact this.symm
    rw [hvn n hn, hvg, h, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_ofReal]
    have : (star (1 : ℂ) * star (V n g) * (-V n g / ((e n - e g : ℝ) : ℂ))).re =
        -(Complex.normSq (V n g) / (e n - e g)) := by
      rw [star_one, one_mul, mul_div_assoc', mul_neg, neg_div, Complex.neg_re,
        Complex.div_ofReal_re]
      congr 2
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      simp
    rw [this]
    field_simp
    ring
  rw [hN, hT, hM] at hmain
  have hblock := (abs_le.mp (block_bound V S v)).2
  rw [hM] at hblock
  have hVgg : |(V g g).re| ≤ K := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (Finset.single_le_sum (f := fun j => ‖V g j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ g)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, ‖V i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ g)
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ =>
    div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  have hPS : P ≤ S2 / Δ := by
    rw [hP, hS2, Finset.sum_div]
    refine Finset.sum_le_sum fun n hn => ?_
    have hDn := hD n hn
    have hDpos : 0 < e n - e g := hΔ.trans_le hDn
    rw [div_div, sq]
    exact div_le_div_of_nonneg_left (Complex.normSq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hDn hDpos.le)
  have hB : (∑ i ∈ S, ∑ j ∈ S, star (v i) * V i j * v j).re - (V g g).re * P ≤ 2 * K * P := by
    have := (abs_le.mp hVgg).1
    nlinarith
  set E := QM.Finite.groundEnergy (diagonal (fun n => (e n : ℂ)) + V)
  set X := (2 * K * S2 + S2 ^ 2) / Δ
  have hX : 2 * K * P + S2 * P ≤ X := by
    have : (2 * K + S2) * P ≤ (2 * K + S2) * (S2 / Δ) :=
      mul_le_mul_of_nonneg_left hPS (by positivity)
    calc 2 * K * P + S2 * P = (2 * K + S2) * P := by ring
      _ ≤ (2 * K + S2) * (S2 / Δ) := this
      _ = X := by ring
  have hX0 : 0 ≤ X := by positivity
  by_contra hcon
  push Not at hcon
  have : (e g + (V g g).re + -S2 + X) * (1 + P) < E * (1 + P) :=
    mul_lt_mul_of_pos_right hcon (by linarith)
  nlinarith [mul_nonneg hX0 hP0]

end Variational

section aux
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma exists_gap (e : ι → ℝ) (g : ι) (hGround : IsSimpleGround e g) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ n, n ≠ g → Δ ≤ e n - e g := by
  by_cases hS : (Finset.univ.erase g).Nonempty
  · refine ⟨(Finset.univ.erase g).inf' hS (fun n => e n - e g), ?_, fun n hn => ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro n hn
      exact sub_pos.mpr (hGround n (Finset.ne_of_mem_erase hn))
    · exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ n⟩)
  · refine ⟨1, one_pos, fun n hn => absurd ⟨n, Finset.mem_erase.mpr ⟨hn, Finset.mem_univ n⟩⟩ hS⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma dipoleCoupling_apply' (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) (n m : ι) :
    dipoleCoupling μ F n m = -∑ a, (F a : ℂ) * μ a n m := by
  simp [dipoleCoupling, Matrix.sum_apply]

omit [Fintype ι] [DecidableEq ι] in
private lemma dipoleCoupling_isHermitian' (μ : κ → Matrix ι ι ℂ)
    (hHerm : ∀ a, (μ a).IsHermitian) (F : κ → ℝ) : (dipoleCoupling μ F).IsHermitian := by
  unfold dipoleCoupling
  refine IsHermitian.neg ?_
  unfold IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_smul, (hHerm a).eq, Complex.star_def, Complex.conj_ofReal]

omit [Fintype ι] [DecidableEq ι] in
private lemma dipoleCoupling_re (μ : κ → Matrix ι ι ℂ) (g : ι) (F : κ → ℝ) :
    (dipoleCoupling μ F g g).re = -(permanentDipole μ g ⬝ᵥ F) := by
  rw [dipoleCoupling_apply', Complex.neg_re, Complex.re_sum]
  simp [permanentDipole, dotProduct, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
private lemma norm_dipoleCoupling_le (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) (n m : ι) :
    ‖dipoleCoupling μ F n m‖ ≤ ‖F‖ * ∑ a, ‖μ a n m‖ := by
  rw [dipoleCoupling_apply', norm_neg, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm F a) (norm_nonneg _)

private lemma abs_quad_le (α : Matrix κ κ ℝ) (F G : κ → ℝ) :
    |F ⬝ᵥ α *ᵥ G| ≤ (∑ a, ∑ b, |α a b|) * (‖F‖ * ‖G‖) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 : |F a| ≤ ‖F‖ := by simpa using norm_le_pi_norm F a
  have h2 : |G b| ≤ ‖G‖ := by simpa using norm_le_pi_norm G b
  have := abs_nonneg (α a b)
  calc |F a| * (|α a b| * |G b|) ≤ ‖F‖ * (|α a b| * ‖G‖) := by gcongr
    _ = |α a b| * (‖F‖ * ‖G‖) := by ring

/-- Two-sided second-order perturbation bound for the lowest eigenvalue of `diagonal e + V`
(`V` Hermitian, gap `Δ ≤ e n − e g` for `n ≠ g`, `K = Σ_ij |V_ij|` with `4K ≤ Δ`):
`|E₀ − (e g + Re V_gg + E⁽²⁾)| ≤ (4K|E⁽²⁾| + E⁽²⁾²)/Δ` with `E⁽²⁾` fqchem's `quadraticShift`. -/
lemma abs_groundEnergy_sub_le (e : ι → ℝ) (V : Matrix ι ι ℂ) (hV : V.IsHermitian) (g : ι) {Δ : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ n, n ≠ g → Δ ≤ e n - e g)
    (hK : 4 * ∑ i, ∑ j, ‖V i j‖ ≤ Δ) :
    |QM.Finite.groundEnergy (diagonal (fun n => (e n : ℂ)) + V) -
        (e g + (V g g).re + quadraticShift e V g)| ≤
      (4 * (∑ i, ∑ j, ‖V i j‖) * |quadraticShift e V g| + quadraticShift e V g ^ 2) / Δ := by
  have hl := lower_bound e V hV g hΔ hgap hK
  have hu := upper_bound e V hV g hΔ hgap
  have hK0 : 0 ≤ ∑ i, ∑ j, ‖V i j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : 4 * (∑ i, ∑ j, ‖V i j‖) * |quadraticShift e V g| / Δ ≤
      (4 * (∑ i, ∑ j, ‖V i j‖) * |quadraticShift e V g| + quadraticShift e V g ^ 2) / Δ := by
    gcongr; nlinarith [sq_nonneg (quadraticShift e V g)]
  have h2 : (2 * (∑ i, ∑ j, ‖V i j‖) * |quadraticShift e V g| + quadraticShift e V g ^ 2) / Δ ≤
      (4 * (∑ i, ∑ j, ‖V i j‖) * |quadraticShift e V g| + quadraticShift e V g ^ 2) / Δ := by
    gcongr; nlinarith [abs_nonneg (quadraticShift e V g)]
  rw [abs_le]; constructor <;> linarith

/-- The Taylor remainder bound with explicit constants. -/
private lemma taylor_bound (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ F : κ → ℝ, ‖F‖ < δ →
      |fieldGroundEnergy e μ F - (e g - permanentDipole μ g ⬝ᵥ F -
        (1 / 2) * (F ⬝ᵥ sosPolarizability e μ g *ᵥ F))| ≤ C * ‖F‖ ^ 3 := by
  obtain ⟨Δ, hΔ, hgap⟩ := exists_gap e g hGround
  set C1 := ∑ i, ∑ j, ∑ a, ‖μ a i j‖ with hC1
  set α := sosPolarizability e μ g
  set C2 := (1 / 2) * ∑ a, ∑ b, |α a b| with hC2
  have hC1n : 0 ≤ C1 := by positivity
  have hC2n : 0 ≤ C2 := by positivity
  refine ⟨(4 * C1 * C2 + C2 ^ 2) / Δ, min 1 (Δ / (4 * C1 + 1)), by positivity, fun F hF => ?_⟩
  have hF1 : ‖F‖ < 1 := hF.trans_le (min_le_left _ _)
  have hF2 : ‖F‖ < Δ / (4 * C1 + 1) := hF.trans_le (min_le_right _ _)
  have hFn := norm_nonneg F
  set V := dipoleCoupling μ F
  have hK : ∑ i, ∑ j, ‖V i j‖ ≤ C1 * ‖F‖ := by
    rw [hC1, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm]; exact norm_dipoleCoupling_le μ F i j
  have hK4 : 4 * ∑ i, ∑ j, ‖V i j‖ ≤ Δ := by
    rw [lt_div_iff₀ (by positivity)] at hF2
    nlinarith
  have hq : quadraticShift e V g = -(1 / 2) * (F ⬝ᵥ α *ᵥ F) :=
    secondOrderFieldEnergy_eq e μ g hHerm F
  have hqb : |quadraticShift e V g| ≤ C2 * ‖F‖ ^ 2 := by
    rw [hq, abs_mul, hC2, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (abs_quad_le α F F) (by norm_num)
  have hcore := abs_groundEnergy_sub_le e V (dipoleCoupling_isHermitian' μ hHerm F) g hΔ hgap hK4
  rw [dipoleCoupling_re, hq] at hcore
  have hE : fieldGroundEnergy e μ F = QM.Finite.groundEnergy (diagonal (fun n => (e n : ℂ)) + V) :=
    rfl
  rw [hE]
  have heq : e g - permanentDipole μ g ⬝ᵥ F - (1 / 2) * (F ⬝ᵥ α *ᵥ F) =
      e g + -(permanentDipole μ g ⬝ᵥ F) + -(1 / 2) * (F ⬝ᵥ α *ᵥ F) := by ring
  rw [heq]
  refine hcore.trans ?_
  rw [← hq]
  have hq0 := abs_nonneg (quadraticShift e V g)
  have hK0 : 0 ≤ ∑ i, ∑ j, ‖V i j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hΔ.le
  have hsq : quadraticShift e V g ^ 2 ≤ (C2 * ‖F‖ ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ hq0 hqb 2
  have hF4 : ‖F‖ ^ 4 ≤ ‖F‖ ^ 3 := pow_le_pow_of_le_one hFn hF1.le (by norm_num)
  have h1 : 4 * (∑ i, ∑ j, ‖V i j‖) * |quadraticShift e V g| ≤ 4 * (C1 * ‖F‖) * (C2 * ‖F‖ ^ 2) := by
    gcongr
  have h2 : (C2 * ‖F‖ ^ 2) ^ 2 ≤ C2 ^ 2 * ‖F‖ ^ 3 := by
    rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_left hF4 (sq_nonneg _)
  nlinarith

end aux

section aux2
variable {κ : Type*} [Fintype κ]

private lemma remainder_comp {r : (κ → ℝ) → ℝ} (hr : r =O[𝓝 0] fun F => ‖F‖ ^ 3) (X : κ → ℝ) :
    (fun h : ℝ => r (h • X)) =o[𝓝 0] fun h => h ^ 2 := by
  have ht : Tendsto (fun h : ℝ => h • X) (𝓝 0) (𝓝 0) := by
    rw [show (0 : κ → ℝ) = (0 : ℝ) • X from (zero_smul ℝ X).symm]
    exact tendsto_id.smul_const X
  have h1 := hr.comp_tendsto ht
  have h2 : (fun h : ℝ => ‖h • X‖ ^ 3) =O[𝓝 0] fun h => h ^ 3 := by
    refine IsBigO.of_bound (‖X‖ ^ 3) (Eventually.of_forall fun h => ?_)
    simp [norm_smul, mul_pow, mul_comm]
  exact (h1.trans h2).trans_isLittleO (isLittleO_pow_pow (by norm_num))

private lemma tendsto_div_sq_of_isLittleO {u : ℝ → ℝ} (hu : u =o[𝓝 0] fun h => h ^ 2) :
    Tendsto (fun h => u h / h ^ 2) (𝓝[≠] 0) (𝓝 0) :=
  hu.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds

private lemma tendsto_div_of_isLittleO {u : ℝ → ℝ} (hu : u =o[𝓝 0] fun h => h ^ 2) :
    Tendsto (fun h => u h / h) (𝓝[≠] 0) (𝓝 0) := by
  have : u =o[𝓝 0] fun h : ℝ => h := hu.trans_isBigO (by
    simpa using (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 1 < 2)).isBigO)
  exact this.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds

private lemma quad_coeff_zero {a b : ℝ}
    (h : (fun t : ℝ => t * a + t ^ 2 * b) =o[𝓝 0] fun t => t ^ 2) :
    b = 0 := by
  have h1 := tendsto_div_sq_of_isLittleO h
  have h2 := tendsto_div_of_isLittleO h
  have h3 : Tendsto (fun t : ℝ => (t * a + t ^ 2 * b) / t) (𝓝[≠] 0) (𝓝 a) := by
    have : Tendsto (fun t : ℝ => a + t * b) (𝓝[≠] 0) (𝓝 a) := by
      have h := (tendsto_const_nhds (x := a) (f := 𝓝 (0:ℝ))).add (tendsto_id.mul_const b)
      simp only [id, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    field_simp
  have ha : a = 0 := tendsto_nhds_unique h3 h2
  subst ha
  have h4 : Tendsto (fun t : ℝ => (t * 0 + t ^ 2 * b) / t ^ 2) (𝓝[≠] 0) (𝓝 b) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    field_simp
    ring
  exact tendsto_nhds_unique h4 h1

private lemma quad_smul (α : Matrix κ κ ℝ) (h : ℝ) (X : κ → ℝ) :
    (h • X) ⬝ᵥ α *ᵥ (h • X) = h ^ 2 * (X ⬝ᵥ α *ᵥ X) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

private lemma quad_neg (α : Matrix κ κ ℝ) (X : κ → ℝ) : (-X) ⬝ᵥ α *ᵥ (-X) = X ⬝ᵥ α *ᵥ X := by
  rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

private lemma quad_polarization (α : Matrix κ κ ℝ) (hα : α.IsSymm) (F G : κ → ℝ) :
    (F + G) ⬝ᵥ α *ᵥ (F + G) - (F - G) ⬝ᵥ α *ᵥ (F - G) = 4 * (F ⬝ᵥ α *ᵥ G) := by
  have hs : G ⬝ᵥ α *ᵥ F = F ⬝ᵥ α *ᵥ G := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hα.eq, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, hs]
  ring

end aux2

/-- The field Hamiltonian `H(F) = diagonal e − Σ_a F_a μ_a` is Hermitian for Hermitian `μ_a`. -/
lemma fieldHamiltonian_isHermitian {ι κ : Type*} [Fintype κ] [DecidableEq ι] (e : ι → ℝ)
    (μ : κ → Matrix ι ι ℂ) (hHerm : ∀ a, (μ a).IsHermitian) (F : κ → ℝ) :
    (fieldHamiltonian e μ F).IsHermitian := by
  refine IsHermitian.add ?_ (dipoleCoupling_isHermitian' μ hHerm F)
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1

/-- **RS-04.1 · Zero-field energy.** For a non-degenerate ground level `g` of `H₀`, the ground-state
energy at zero field is `e g`. -/
theorem fieldGroundEnergy_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (hGround : IsSimpleGround e g) :
    fieldGroundEnergy e μ 0 = e g := by
  obtain ⟨Δ, hΔ, hgap⟩ := exists_gap e g hGround
  have h0 : dipoleCoupling μ 0 = 0 := by simp [dipoleCoupling]
  have := abs_groundEnergy_sub_le e 0 isHermitian_zero g hΔ hgap (by simp [hΔ.le])
  simp only [Matrix.zero_apply, norm_zero, Finset.sum_const_zero, mul_zero,
    Complex.zero_re, add_zero, quadraticShift, Complex.normSq_zero, zero_div, abs_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  have h := abs_nonpos_iff.mp this
  unfold fieldGroundEnergy fieldHamiltonian
  rw [h0, add_zero]
  linarith

/-- **RS-04.2 · Second-order expansion of the exact ground-state energy in the field.** For
Hermitian dipole components and a non-degenerate ground state,
`E₀(F) = e g − d·F − ½ Fᵀ α^SOS F + O(‖F‖³)` as `F → 0`. -/
theorem fieldGroundEnergy_isBigO {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) :
    (fun F => fieldGroundEnergy e μ F - (e g - permanentDipole μ g ⬝ᵥ F -
        (1 / 2) * (F ⬝ᵥ sosPolarizability e μ g *ᵥ F))) =O[𝓝 0] fun F => ‖F‖ ^ 3 := by
  obtain ⟨C, δ, hδ, hb⟩ := taylor_bound e μ g hHerm hGround
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with F hF
  rw [mem_ball_zero_iff] at hF
  simpa [Real.norm_eq_abs] using hb F hF

/-- **RS-04.3 · Dipole moment as the first energy derivative.** Under the same hypotheses the exact
ground-state energy is differentiable at zero field, with derivative `F ↦ −Σ_a d_a F_a`. -/
theorem hasFDerivAt_fieldGroundEnergy {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) :
    HasFDerivAt (fieldGroundEnergy e μ)
      (-∑ a, permanentDipole μ g a • (ContinuousLinearMap.proj a : (κ → ℝ) →L[ℝ] ℝ)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hr := (fieldGroundEnergy_isBigO e μ g hHerm hGround).trans_isLittleO
    (isLittleO_norm_pow_id (by norm_num : 1 < 3))
  have hq : (fun F : κ → ℝ => -(1 / 2) * (F ⬝ᵥ sosPolarizability e μ g *ᵥ F)) =o[𝓝 0]
      fun F => F := by
    refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (by norm_num : 1 < 2))
    refine IsBigO.of_bound ((1 / 2) * ∑ a, ∑ b, |sosPolarizability e μ g a b|)
      (Eventually.of_forall fun F => ?_)
    rw [Real.norm_eq_abs, abs_mul, norm_pow, norm_norm, abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (abs_quad_le _ F F) (by norm_num)
  refine (hr.add hq).congr_left fun F => ?_
  rw [zero_add, fieldGroundEnergy_zero e μ g hGround]
  simp [dotProduct]
  ring

/-- **RS-04.4 · Hellmann–Feynman form of the dipole.** `−∂E₀/∂F_a (0) = ⟨g|μ_a|g⟩`. -/
theorem fderiv_fieldGroundEnergy_single {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (a : κ) :
    ((-fderiv ℝ (fieldGroundEnergy e μ) 0 (Pi.single a 1) : ℝ) : ℂ) = μ a g g := by
  rw [(hasFDerivAt_fieldGroundEnergy e μ g hHerm hGround).fderiv]
  simp [Pi.single_apply, permanentDipole]
  exact (hHerm a).coe_re_apply_self g

/-- **RS-04.5 · Finite-field dipole moment.** The central difference of the exact energy along a
field direction `F` converges to minus the dipole component, `[E₀(hF) − E₀(−hF)] / (2h) → −d·F`. -/
theorem tendsto_finiteField_dipole {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (F : κ → ℝ) :
    Tendsto (fun h : ℝ =>
        (fieldGroundEnergy e μ (h • F) - fieldGroundEnergy e μ ((-h) • F)) / (2 * h))
      (𝓝[≠] 0) (𝓝 (-(permanentDipole μ g ⬝ᵥ F))) := by
  set α := sosPolarizability e μ g
  set d := permanentDipole μ g
  set r : (κ → ℝ) → ℝ := fun F => fieldGroundEnergy e μ F - (e g - d ⬝ᵥ F -
    (1 / 2) * (F ⬝ᵥ α *ᵥ F)) with hr
  have hO : r =O[𝓝 0] fun F => ‖F‖ ^ 3 := fieldGroundEnergy_isBigO e μ g hHerm hGround
  have h1 := tendsto_div_of_isLittleO (remainder_comp hO F)
  have h2 := tendsto_div_of_isLittleO (remainder_comp hO (-F))
  have hlim := (tendsto_const_nhds (x := -(d ⬝ᵥ F))).add ((h1.sub h2).div_const 2)
  rw [sub_zero, zero_div, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hE : ∀ X, fieldGroundEnergy e μ X = r X + (e g - d ⬝ᵥ X - (1 / 2) * (X ⬝ᵥ α *ᵥ X)) :=
    fun X => by simp [hr]
  have hneg : (-h) • F = h • (-F) := by rw [neg_smul, smul_neg]
  have hh' : h ≠ 0 := hh
  rw [hE, hE (( -h) • F), hneg, quad_smul, quad_smul, quad_neg, dotProduct_smul, dotProduct_smul,
    dotProduct_neg, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- **RS-04.6 · Finite-field polarizability.** The four-point second difference of the exact
energy converges to minus the polarizability form,
`[E₀(h(F+G)) − E₀(h(F−G)) − E₀(h(G−F)) + E₀(−h(F+G))] / (4h²) → −Fᵀ α^SOS G`. -/
theorem tendsto_finiteField_polarizability {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (F G : κ → ℝ) :
    Tendsto (fun h : ℝ =>
        (fieldGroundEnergy e μ (h • (F + G)) - fieldGroundEnergy e μ (h • (F - G)) -
          fieldGroundEnergy e μ (h • (G - F)) + fieldGroundEnergy e μ (h • -(F + G))) /
          (4 * h ^ 2))
      (𝓝[≠] 0) (𝓝 (-(F ⬝ᵥ sosPolarizability e μ g *ᵥ G))) := by
  set α := sosPolarizability e μ g
  have hα : α.IsSymm := sosPolarizability_isSymm e μ g hHerm
  set d := permanentDipole μ g
  set r : (κ → ℝ) → ℝ := fun F => fieldGroundEnergy e μ F - (e g - d ⬝ᵥ F -
    (1 / 2) * (F ⬝ᵥ α *ᵥ F)) with hr
  have hO : r =O[𝓝 0] fun F => ‖F‖ ^ 3 := fieldGroundEnergy_isBigO e μ g hHerm hGround
  have t1 := tendsto_div_sq_of_isLittleO (remainder_comp hO (F + G))
  have t2 := tendsto_div_sq_of_isLittleO (remainder_comp hO (F - G))
  have t3 := tendsto_div_sq_of_isLittleO (remainder_comp hO (G - F))
  have t4 := tendsto_div_sq_of_isLittleO (remainder_comp hO (-(F + G)))
  have hlim := (tendsto_const_nhds (x := -(F ⬝ᵥ α *ᵥ G))).add
    ((((t1.sub t2).sub t3).add t4).div_const 4)
  rw [sub_zero, sub_zero, add_zero, zero_div, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hE : ∀ X, fieldGroundEnergy e μ X = r X + (e g - d ⬝ᵥ X - (1 / 2) * (X ⬝ᵥ α *ᵥ X)) :=
    fun X => by simp [hr]
  have hh' : h ≠ 0 := hh
  have hGF : G - F = -(F - G) := (neg_sub F G).symm
  have hpol := quad_polarization α hα F G
  rw [hE (h • (F + G)), hE (h • (F - G)), hE (h • (G - F)), hE (h • -(F + G)),
    quad_smul, quad_smul, quad_smul, quad_smul, quad_neg, hGF, quad_neg]
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_neg, dotProduct_add, dotProduct_sub]
  have : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  field_simp
  linear_combination (2 * h ^ 2) * hpol

/-- **RS-04.7 · Energy-derivative and perturbative polarizabilities agree (equivalence with
RS-02).** For Hermitian dipole components and a non-degenerate ground state, `α` is minus twice the
quadratic Taylor coefficient of the exact energy iff it is the static polarizability defined by
the second-order Rayleigh–Schrödinger energy. -/
theorem isFieldPolarizability_iff_isStaticPolarizability {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (α : Matrix κ κ ℝ) :
    IsFieldPolarizability e μ α ↔ IsStaticPolarizability e μ g α := by
  have hO := fieldGroundEnergy_isBigO e μ g hHerm hGround
  have hE0 := fieldGroundEnergy_zero e μ g hGround
  constructor
  · rintro ⟨hsym, d, hd⟩
    refine ⟨hsym, fun X => ?_⟩
    rw [secondOrderFieldEnergy_eq e μ g hHerm]
    have hdiff := hd.sub (hO.trans_isLittleO (isLittleO_norm_pow_norm_pow (by norm_num : 2 < 3)))
    have ht : Tendsto (fun h : ℝ => h • X) (𝓝 0) (𝓝 0) := by
      rw [show (0 : κ → ℝ) = (0 : ℝ) • X from (zero_smul ℝ X).symm]
      exact tendsto_id.smul_const X
    have hc := hdiff.comp_tendsto ht
    have hb : (fun h : ℝ => ‖h • X‖ ^ 2) =O[𝓝 0] fun h => h ^ 2 := by
      refine IsBigO.of_bound (‖X‖ ^ 2) (Eventually.of_forall fun h => ?_)
      simp [norm_smul, mul_pow, mul_comm]
    have hu := hc.trans_isBigO hb
    have key := quad_coeff_zero (a := (d - permanentDipole μ g) ⬝ᵥ X)
      (b := (1 / 2) * (X ⬝ᵥ α *ᵥ X - X ⬝ᵥ sosPolarizability e μ g *ᵥ X)) (hu.congr_left fun h => by
        simp only [Function.comp_apply, hE0, quad_smul, dotProduct_smul, smul_eq_mul,
          sub_dotProduct]
        ring)
    linarith
  · intro hst
    rw [(isStaticPolarizability_iff e μ g hHerm α).mp hst]
    refine ⟨sosPolarizability_isSymm e μ g hHerm, permanentDipole μ g, ?_⟩
    rw [hE0]
    exact hO.trans_isLittleO (isLittleO_norm_pow_norm_pow (by norm_num : 2 < 3))

/-- **RS-04.8 · The energy-derivative polarizability is the sum over states.** Under the same
hypotheses, `α` is minus twice the quadratic Taylor coefficient of `E₀` iff
`α_ab = 2 Σ_{n≠g} Re(⟨g|μ_a|n⟩⟨n|μ_b|g⟩) / (e n − e g)`. -/
theorem isFieldPolarizability_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (α : Matrix κ κ ℝ) :
    IsFieldPolarizability e μ α ↔ α = sosPolarizability e μ g := by
  rw [isFieldPolarizability_iff_isStaticPolarizability e μ g hHerm hGround,
    isStaticPolarizability_iff e μ g hHerm]

end Coelestis.Response
