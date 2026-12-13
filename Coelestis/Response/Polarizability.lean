import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Field

/-!
# RS-02, RS-03 · Static polarizability: sum over states, positive semidefinite (proof)

Proofs of the statements in `CoelestisStatements/Response/Polarizability.lean`, under the same
names; definitions and the setting are documented there. The polarizability is defined through
the second-order Rayleigh–Schrödinger energy of QM-06 (fqchem `quadraticShift`), not as the second
derivative of the exact eigenvalue.

Proof sketch:
1. Hermiticity gives `conj ⟨n|μ_a|g⟩ = ⟨g|μ_a|n⟩`, so
   `|⟨n|F·μ|g⟩|² = Σ_ab F_a F_b Re(⟨g|μ_a|n⟩⟨n|μ_b|g⟩)`; summing over `n ≠ g` with weight
   `2 / (e n − e g)` gives RS-03.1, and with weight `1 / (e g − e n)` gives `E⁽²⁾ = −½ Fᵀ α F`
   (RS-02.1).
2. `Re(z w) = Re(conj z conj w)` gives the symmetry (RS-02.2). A symmetric matrix is determined by
   its quadratic form (evaluate at `e_i` and `e_i + e_j`), which gives uniqueness in RS-02.3.
3. RS-02.4 is fqchem's `nondegenerateExpansion` (QM-06.1) for `V(F) = −Σ F_a μ_a`, which is
   Hermitian, combined with RS-02.1.
4. RS-02.5 expands the matrix product with the diagonal reduced resolvent.
5. With `e n − e g > 0` every term of RS-03.1 is nonnegative: `α` is positive semidefinite
   (RS-03.2), and its diagonal is nonnegative (RS-03.3).

Catalogue ids RS-02 (propositions RS-02.1–RS-02.5) and RS-03 (RS-03.1–RS-03.3).
-/

namespace Coelestis.Response

open Matrix FQChem.StatePrep.PerturbationTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The reference level `g` is a non-degenerate ground state: every other eigenvalue of `H₀`
lies strictly above `e g`. -/
def IsSimpleGround (e : ι → ℝ) (g : ι) : Prop := ∀ n, n ≠ g → e g < e n

/-- The dipole coupling to a static uniform field `F`: `V(F) = −Σ_a F_a μ_a`, so that
`H(F) = H₀ + V(F)`. -/
noncomputable def dipoleCoupling (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) : Matrix ι ι ℂ :=
  -∑ a, (F a : ℂ) • μ a

/-- The second-order Rayleigh–Schrödinger energy of level `g` in the field `F`,
`E⁽²⁾(F) = Σ_{n≠g} |⟨n|V(F)|g⟩|² / (e g − e n)`: fqchem's `quadraticShift` (QM-06) applied to
`V(F) = dipoleCoupling μ F`. -/
noncomputable def secondOrderFieldEnergy (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (F : κ → ℝ) :
    ℝ :=
  quadraticShift e (dipoleCoupling μ F) g

/-- The sum-over-states polarizability
`α_ab = 2 Σ_{n≠g} Re(⟨g|μ_a|n⟩⟨n|μ_b|g⟩) / (e n − e g)`. -/
noncomputable def sosPolarizability (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) : Matrix κ κ ℝ :=
  Matrix.of fun a b => 2 * ∑ n ∈ Finset.univ.erase g, (μ a g n * μ b n g).re / (e n - e g)

/-- The reduced resolvent in the eigenbasis: diagonal, with entry
`1 / (e n − e g)` for `n ≠ g` and `0` on the reference state. For a non-degenerate
reference, this is the inverse of `H₀ − E₀` on the range of `Q = 1 − |g⟩⟨g|`, extended
by zero. For additional zero gaps, Lean sets the corresponding inverse to zero. -/
noncomputable def reducedResolvent (e : ι → ℝ) (g : ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun n => if n = g then 0 else (((e n - e g)⁻¹ : ℝ) : ℂ)

/-- `α` is the static polarizability of level `g`: a real symmetric matrix with
`E⁽²⁾(F) = −½ Σ_ab F_a α_ab F_b` for every real field `F`. -/
def IsStaticPolarizability (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι) (α : Matrix κ κ ℝ) : Prop :=
  α.IsSymm ∧ ∀ F : κ → ℝ, secondOrderFieldEnergy e μ g F = -(1 / 2) * (F ⬝ᵥ α *ᵥ F)

/-! ### Auxiliary lemmas -/

omit [Fintype ι] [DecidableEq ι] in
private lemma normSq_coupling (μ : κ → Matrix ι ι ℂ) (hHerm : ∀ a, (μ a).IsHermitian)
    (F : κ → ℝ) (n g : ι) :
    Complex.normSq (∑ a, (F a : ℂ) * μ a n g) =
      ∑ a, ∑ b, F a * F b * (μ a g n * μ b n g).re := by
  have hre : ∀ z : ℂ, Complex.normSq z = ((starRingEnd ℂ) z * z).re := fun z => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [hre, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : (starRingEnd ℂ) (μ a n g) = μ a g n := by
    have := congrFun (congrFun (hHerm a) g) n
    rw [conjTranspose_apply] at this
    exact this
  rw [map_mul, h, Complex.conj_ofReal]
  have : (F a : ℂ) * μ a g n * ((F b : ℂ) * μ b n g) = ((F a * F b : ℝ) : ℂ) * (μ a g n * μ b n g) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]

omit [Fintype ι] [DecidableEq ι] in
private lemma coupling_apply (μ : κ → Matrix ι ι ℂ) (F : κ → ℝ) (n g : ι) :
    dipoleCoupling μ F n g = -∑ a, (F a : ℂ) * μ a n g := by
  simp [dipoleCoupling, Matrix.sum_apply]

private lemma quad_apply (α : Matrix κ κ ℝ) (F : κ → ℝ) :
    F ⬝ᵥ α *ᵥ F = ∑ a, ∑ b, F a * α a b * F b := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma quad_single (α : Matrix κ κ ℝ) [DecidableEq κ] (i j : κ) :
    (Pi.single i 1 + Pi.single j 1 : κ → ℝ) ⬝ᵥ α *ᵥ (Pi.single i 1 + Pi.single j 1) =
      α i i + α i j + α j i + α j j := by
  simp only [dotProduct_add, add_dotProduct, mulVec_add, mulVec_single_one, single_one_dotProduct]
  simp [Matrix.col_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
private lemma dipoleCoupling_isHermitian (μ : κ → Matrix ι ι ℂ) (hHerm : ∀ a, (μ a).IsHermitian)
    (F : κ → ℝ) : (dipoleCoupling μ F).IsHermitian := by
  unfold dipoleCoupling
  refine IsHermitian.neg ?_
  unfold IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_smul, (hHerm a).eq, Complex.star_def, Complex.conj_ofReal]

/-! ### RS-02 and RS-03 -/

/-- **RS-03.1 · Quadratic form as a sum of squares.** For Hermitian dipole components,
`Σ_ab F_a α_ab F_b = 2 Σ_{n≠g} |⟨n|F·μ|g⟩|² / (e n − e g)`, where `⟨n|F·μ|g⟩ = Σ_a F_a μ_a n g`. -/
theorem sosPolarizability_quadratic_form (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (F : κ → ℝ) :
    F ⬝ᵥ sosPolarizability e μ g *ᵥ F =
      2 * ∑ n ∈ Finset.univ.erase g,
        Complex.normSq (∑ a, (F a : ℂ) * μ a n g) / (e n - e g) := by
  rw [quad_apply]
  simp only [sosPolarizability, Matrix.of_apply, normSq_coupling μ hHerm, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun n _ => ?_
  ring

/-- **RS-02.1 · Second-order field energy as a sum over states.** For Hermitian dipole
components, `E⁽²⁾(F) = −½ Fᵀ α F` with `α` the sum-over-states polarizability. -/
theorem secondOrderFieldEnergy_eq (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (F : κ → ℝ) :
    secondOrderFieldEnergy e μ g F = -(1 / 2) * (F ⬝ᵥ sosPolarizability e μ g *ᵥ F) := by
  rw [sosPolarizability_quadratic_form e μ g hHerm, secondOrderFieldEnergy, quadraticShift,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coupling_apply, Complex.normSq_neg]
  by_cases h : e g - e n = 0
  · have h' : e n - e g = 0 := by linarith
    simp [h, h']
  · have h' : e n - e g ≠ 0 := fun h'' => h (by linarith)
    field_simp
    ring

omit [Fintype κ] in
/-- **RS-02.2 · Symmetry.** For Hermitian dipole components the sum-over-states polarizability
is a real symmetric matrix, `α_ab = α_ba`. -/
theorem sosPolarizability_isSymm (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) : (sosPolarizability e μ g).IsSymm := by
  ext a b
  simp only [transpose_apply, sosPolarizability, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have ha : (starRingEnd ℂ) (μ a n g) = μ a g n := by
    have := congrFun (congrFun (hHerm a) g) n
    rwa [conjTranspose_apply] at this
  have hb : (starRingEnd ℂ) (μ b n g) = μ b g n := by
    have := congrFun (congrFun (hHerm b) g) n
    rwa [conjTranspose_apply] at this
  rw [← ha, ← hb]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **RS-02.3 · Sum-over-states expression for the static polarizability.** For Hermitian dipole
components, a matrix `α` is the static polarizability (symmetric, with `E⁽²⁾(F) = −½ Fᵀ α F`) if
and only if `α_ab = 2 Σ_{n≠g} Re(⟨g|μ_a|n⟩⟨n|μ_b|g⟩) / (e n − e g)`. -/
theorem isStaticPolarizability_iff (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (α : Matrix κ κ ℝ) :
    IsStaticPolarizability e μ g α ↔ α = sosPolarizability e μ g := by
  classical
  constructor
  · rintro ⟨hSymm, hE⟩
    set β := sosPolarizability e μ g
    have hβ : β.IsSymm := sosPolarizability_isSymm e μ g hHerm
    have hq : ∀ F : κ → ℝ, F ⬝ᵥ α *ᵥ F = F ⬝ᵥ β *ᵥ F := fun F => by
      have h1 := hE F
      rw [secondOrderFieldEnergy_eq e μ g hHerm] at h1
      linarith
    have hdiag : ∀ i, α i i = β i i := fun i => by
      have h := hq (Pi.single i 1)
      simpa [mulVec_single_one, single_one_dotProduct] using h
    ext i j
    have h := hq (Pi.single i 1 + Pi.single j 1)
    rw [quad_single, quad_single, hdiag i, hdiag j] at h
    have hα : α j i = α i j := by
      have := congrFun (congrFun hSymm i) j
      simpa [transpose_apply] using this
    have hβ' : β j i = β i j := by
      have := congrFun (congrFun hβ i) j
      simpa [transpose_apply] using this
    linarith
  · rintro rfl
    exact ⟨sosPolarizability_isSymm e μ g hHerm, secondOrderFieldEnergy_eq e μ g hHerm⟩

/-- **RS-02.4 · Link to the Rayleigh–Schrödinger coefficient equations (QM-06).** For a
non-degenerate ground state and Hermitian dipole components, fqchem's second-order coefficient
equations for `diagonal e + V(F)` have a solution, and every solution has quadratic energy
coefficient `E₂ = −½ Fᵀ α F` with the sum-over-states `α`. -/
theorem coefficientEquations_sosPolarizability (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (F : κ → ℝ) :
    (∃ c₁ c₂ E₁ E₂, CoefficientEquations e (dipoleCoupling μ F) g c₁ c₂ E₁ E₂) ∧
    ∀ c₁ c₂ E₁ E₂, CoefficientEquations e (dipoleCoupling μ F) g c₁ c₂ E₁ E₂ →
      E₂ = ((-(1 / 2) * (F ⬝ᵥ sosPolarizability e μ g *ᵥ F) : ℝ) : ℂ) := by
  have hnd : Nondegenerate e g := fun n hn => (hGround n hn).ne'
  have hexp := nondegenerateExpansion e (dipoleCoupling μ F) g hnd
    (dipoleCoupling_isHermitian μ hHerm F)
  refine ⟨?_, fun c₁ c₂ E₁ E₂ h => ?_⟩
  · obtain ⟨b, hb⟩ := hexp.1
    exact ⟨_, b, _, _, hb⟩
  · rw [(hexp.2 c₁ c₂ E₁ E₂ h).2.2, ← secondOrderFieldEnergy_eq e μ g hHerm]
    rfl

omit [Fintype κ] in
/-- **RS-02.5 · Reduced-resolvent form.** `α_ab = 2 Re ⟨g|μ_a R μ_b|g⟩` with the reduced
resolvent `R = Q (H₀ − E₀)⁻¹ Q`. -/
theorem sosPolarizability_eq_reducedResolvent (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (a b : κ) :
    sosPolarizability e μ g a b = 2 * ((μ a * reducedResolvent e g * μ b) g g).re := by
  simp only [sosPolarizability, Matrix.of_apply, reducedResolvent]
  rw [Matrix.mul_apply, Complex.re_sum]
  simp only [Matrix.mul_diagonal]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g)]
  simp only [ite_true, mul_zero, zero_mul, Complex.zero_re, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.ne_of_mem_erase hn, ↓reduceIte]
  have : μ a g n * ((((e n - e g)⁻¹ : ℝ) : ℂ)) * μ b n g =
      (((e n - e g)⁻¹ : ℝ) : ℂ) * (μ a g n * μ b n g) := by ring
  rw [this, Complex.re_ofReal_mul, div_eq_inv_mul]

/-- **RS-03.2 · The static ground-state polarizability is positive semidefinite.** For a
non-degenerate ground state and Hermitian dipole components, `α` is real symmetric and
`Σ_ab F_a α_ab F_b ≥ 0` for every real `F`. -/
theorem sosPolarizability_posSemidef (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) :
    (sosPolarizability e μ g).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun F => ?_
  · exact sosPolarizability_isSymm e μ g hHerm
  · rw [star_trivial, sosPolarizability_quadratic_form e μ g hHerm]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun n hn => div_nonneg
      (Complex.normSq_nonneg _) ?_)
    linarith [hGround n (Finset.ne_of_mem_erase hn)]

/-- **RS-03.3 · Diagonal polarizabilities are nonnegative.** Under the same hypotheses,
`α_aa ≥ 0` for every field direction `a`. -/
theorem sosPolarizability_diag_nonneg (e : ι → ℝ) (μ : κ → Matrix ι ι ℂ) (g : ι)
    (hHerm : ∀ a, (μ a).IsHermitian) (hGround : IsSimpleGround e g) (a : κ) :
    0 ≤ sosPolarizability e μ g a a :=
  (sosPolarizability_posSemidef e μ g hHerm hGround).diag_nonneg

end Coelestis.Response
