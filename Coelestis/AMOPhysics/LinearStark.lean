import Coelestis.QuantumFoundations.DegeneratePerturbation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# AM-04 · Linear Stark effect of the hydrogen n = 2 level

**Theory.** In a uniform field `F` the hydrogen `n = 2` level (2s, 2p₀, 2p₊₁, 2p₋₁) splits linearly
into `E₂ + 3ea₀F`, `E₂ − 3ea₀F` and `E₂` (twice); the zeroth-order states are the parabolic
combinations `(2s ∓ 2p₀)/√2` and `2p±1`. Catalogue id AM-04 (propositions AM-04.1–AM-04.6).

**Setting.** As in `CoelestisStatements/AMOPhysics/LinearStark.lean`: the `n = 2` block `Fin 4` is the
input, `H₀ = E₂ · 1` there (so `P = 1`), and the dipole matrix element `⟨2s|z|2p₀⟩ = −3a₀` together
with the zero pattern from the selection rules is taken as given.

**Proof sketch.** `F e z` acts on `x` as `x ↦ (c x₁, c x₀, 0, 0)` with `c = −3ea₀F`; the eigenvalue
equations of the 2 × 2 block `[[0, c], [c, 0]]` give `μ = ±c` (with `x₂ = x₃ = 0`) or `μ = 0`.
The degenerate-perturbation results come from QM-07: `degenerate_first_order` (QM-07.1) gives
`V ψ(0) = E′ ψ(0)` for any branch, `degenerate_first_order_hasEigenvalue` (QM-07.2) turns it into an
eigenvalue of `PVP = V`, and `degenerate_block_splitting` (QM-07.6) gives the first-order splitting.
-/

namespace Coelestis.AMOPhysics

open Matrix Filter Topology

/-- Matrix of `z` on the hydrogen `n = 2` block in the basis `0 = 2s`, `1 = 2p₀`, `2 = 2p₊₁`,
`3 = 2p₋₁`: only `⟨2s|z|2p₀⟩ = ⟨2p₀|z|2s⟩ = −3a₀` (Bohr radius `a₀`) are nonzero. Input, not derived. -/
noncomputable def starkZ (a₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -3 * (a₀ : ℂ), 0, 0; -3 * (a₀ : ℂ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The Stark perturbation per unit field, `e z`. -/
noncomputable def starkV (e a₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (e : ℂ) • starkZ a₀

/-- The `n = 2` block Hamiltonian in the field `F`: `H(F) = E₂ · 1 + F e z`. -/
noncomputable def starkH (E₂ e a₀ F : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (E₂ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (F : ℂ) • starkV e a₀

/-- Parabolic state `(2s − 2p₀)/√2`. -/
noncomputable def stateSMinusP0 : Fin 4 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℝ), -((Real.sqrt 2)⁻¹ : ℝ), 0, 0]

/-- Parabolic state `(2s + 2p₀)/√2`. -/
noncomputable def stateSPlusP0 : Fin 4 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℝ), ((Real.sqrt 2)⁻¹ : ℝ), 0, 0]

/-- The state `2p₊₁`. -/
def state2p1 : Fin 4 → ℂ := ![0, 0, 1, 0]

/-- The state `2p₋₁`. -/
def state2pm1 : Fin 4 → ℂ := ![0, 0, 0, 1]

open Coelestis.QuantumFoundations

/-! ### Auxiliary facts -/

private theorem starkV_mulVec (e a₀ : ℝ) (x : Fin 4 → ℂ) :
    starkV e a₀ *ᵥ x = ![-(3 * e * a₀) * x 1, -(3 * e * a₀) * x 0, 0, 0] := by
  ext i; fin_cases i <;> simp [starkV, starkZ, mulVec, dotProduct, Fin.sum_univ_four] <;> left <;> ring

private theorem starkH_mulVec (E₂ e a₀ F : ℝ) (x : Fin 4 → ℂ) :
    starkH E₂ e a₀ F *ᵥ x = (E₂ : ℂ) • x + (F : ℂ) • (starkV e a₀ *ᵥ x) := by
  simp [starkH, Matrix.add_mulVec, Matrix.smul_mulVec]

private theorem vec4_eq_zero (x : Fin 4 → ℂ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0)
    (h3 : x 3 = 0) : x = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2, h3]

/-- Eigenvalues of the coupling block `[[0, c], [c, 0]] ⊕ 0`. -/
private theorem coupling_eig (c μ : ℂ) (x : Fin 4 → ℂ) (hx : x ≠ 0)
    (h0 : c * x 1 = μ * x 0) (h1 : c * x 0 = μ * x 1) (h2 : 0 = μ * x 2) (h3 : 0 = μ * x 3) :
    μ = -c ∨ μ = c ∨ μ = 0 := by
  by_cases hμ : μ = 0
  · exact Or.inr (Or.inr hμ)
  have hx2 : x 2 = 0 := (mul_eq_zero.mp h2.symm).resolve_left hμ
  have hx3 : x 3 = 0 := (mul_eq_zero.mp h3.symm).resolve_left hμ
  have e0 : (μ - c) * (μ + c) * x 0 = 0 := by linear_combination (-μ) * h0 + (-c) * h1
  have e1 : (μ - c) * (μ + c) * x 1 = 0 := by linear_combination (-c) * h0 + (-μ) * h1
  by_cases hq : (μ - c) * (μ + c) = 0
  · rcases mul_eq_zero.mp hq with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inl (eq_neg_of_add_eq_zero_left h)
  · exact absurd (vec4_eq_zero x ((mul_eq_zero.mp e0).resolve_left hq)
      ((mul_eq_zero.mp e1).resolve_left hq) hx2 hx3) hx

/-! ### Statements -/

/-- **AM-04.1 (eigenvectors of the degenerate block `PVP`).** -/
theorem stark_block_eigenvectors (e a₀ F : ℝ) :
    ((F : ℂ) • starkV e a₀) *ᵥ stateSMinusP0 = (3 * e * a₀ * F : ℂ) • stateSMinusP0 ∧
      ((F : ℂ) • starkV e a₀) *ᵥ stateSPlusP0 = (-(3 * e * a₀ * F) : ℂ) • stateSPlusP0 ∧
      ((F : ℂ) • starkV e a₀) *ᵥ state2p1 = (0 : ℂ) • state2p1 ∧
      ((F : ℂ) • starkV e a₀) *ᵥ state2pm1 = (0 : ℂ) • state2pm1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Matrix.smul_mulVec, starkV_mulVec]
    ext i; fin_cases i <;>
      simp [stateSMinusP0, stateSPlusP0, state2p1, state2pm1] <;> ring

/-- **AM-04.2 (secular equation).** -/
theorem stark_secular_det (e a₀ F : ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (F : ℂ) • starkV e a₀).det =
      (μ - 3 * e * a₀ * F) * (μ + 3 * e * a₀ * F) * μ ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, starkV, starkZ, Matrix.submatrix,
    Fin.succAbove, Matrix.one_apply]
  ring

/-- **AM-04.3 (first-order energies and splitting).** -/
theorem stark_first_order_energies (E₂ e a₀ F : ℝ) :
    starkH E₂ e a₀ F *ᵥ stateSMinusP0 = ((E₂ : ℂ) + 3 * e * a₀ * F) • stateSMinusP0 ∧
      starkH E₂ e a₀ F *ᵥ stateSPlusP0 = ((E₂ : ℂ) - 3 * e * a₀ * F) • stateSPlusP0 ∧
      starkH E₂ e a₀ F *ᵥ state2p1 = (E₂ : ℂ) • state2p1 ∧
      starkH E₂ e a₀ F *ᵥ state2pm1 = (E₂ : ℂ) • state2pm1 ∧
      (e * a₀ * F ≠ 0 →
        (E₂ : ℂ) + 3 * e * a₀ * F ≠ (E₂ : ℂ) - 3 * e * a₀ * F ∧
          (E₂ : ℂ) + 3 * e * a₀ * F ≠ (E₂ : ℂ) ∧ (E₂ : ℂ) - 3 * e * a₀ * F ≠ (E₂ : ℂ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := stark_block_eigenvectors e a₀ 1
  simp only [Complex.ofReal_one, one_smul, mul_one] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [starkH_mulVec, h1, smul_smul, ← add_smul]; ring_nf
  · rw [starkH_mulVec, h2, smul_smul, ← add_smul]; ring_nf
  · rw [starkH_mulVec, h3, smul_smul, mul_zero, zero_smul, add_zero]
  · rw [starkH_mulVec, h4, smul_smul, mul_zero, zero_smul, add_zero]
  · intro hne
    have hF : (F : ℂ) ≠ 0 := by
      intro h; apply hne; rw [Complex.ofReal_eq_zero.mp h, mul_zero]
    have hea : ((3 * e * a₀ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; intro h; apply hne
      have : e * a₀ = 0 := by linarith
      rw [this, zero_mul]
    push_cast at hea
    have hP : (1 : Matrix (Fin 4) (Fin 4) ℂ) * ((E₂ : ℂ) • 1) = (E₂ : ℂ) • 1 := by simp
    have hV : ∀ x : Fin 4 → ℂ, (1 * starkV e a₀ * 1) *ᵥ x = starkV e a₀ *ᵥ x := by simp
    have split := fun (x y : Fin 4 → ℂ) (μ ν : ℂ) hxμ hyν hμν =>
      (degenerate_block_splitting ((E₂ : ℂ) • 1) (starkV e a₀) 1 (E₂ : ℂ) (by simp) hP (F : ℂ)
        hF x y μ ν (one_mulVec x) (one_mulVec y) (by rw [hV]; exact hxμ) (by rw [hV]; exact hyν)
        hμν).2.2
    have hpm : (3 * e * a₀ : ℂ) ≠ -(3 * e * a₀) := by
      intro h; apply hea; linear_combination h / 2
    have h0p : (3 * e * a₀ : ℂ) ≠ 0 := hea
    have h0m : -(3 * e * a₀ : ℂ) ≠ 0 := neg_ne_zero.mpr hea
    refine ⟨?_, ?_, ?_⟩
    · have := split _ _ _ _ h1 h2 hpm
      intro h; apply this; linear_combination h
    · have := split _ _ _ _ h1 h3 h0p
      intro h; apply this; linear_combination h
    · have := split _ _ _ _ h2 h3 h0m
      intro h; apply this; linear_combination h

/-- **AM-04.6 (spectrum of the block Hamiltonian, linear in `F`).** -/
theorem stark_spectrum (E₂ e a₀ F : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (toLin' (starkH E₂ e a₀ F)) μ ↔
      μ = (E₂ : ℂ) + 3 * e * a₀ * F ∨ μ = (E₂ : ℂ) - 3 * e * a₀ * F ∨ μ = (E₂ : ℂ) := by
  constructor
  · intro hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hxe := hx.apply_eq_smul
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, starkH_mulVec, starkV_mulVec] at hxe
    have c0 := congrFun hxe 0
    have c1 := congrFun hxe 1
    have c2 := congrFun hxe 2
    have c3 := congrFun hxe 3
    simp at c0 c1 c2 c3
    rcases coupling_eig (-(3 * e * a₀ * F)) (μ - E₂) x hx.2
      (by linear_combination c0) (by linear_combination c1)
      (by rcases c2 with h | h <;> simp [h]) (by rcases c3 with h | h <;> simp [h]) with h | h | h
    · left; linear_combination h
    · right; left; linear_combination h
    · right; right; linear_combination h
  · obtain ⟨h1, h2, h3, -, -⟩ := stark_first_order_energies E₂ e a₀ F
    have mk : ∀ (v : Fin 4 → ℂ) (ν : ℂ), v ≠ 0 → starkH E₂ e a₀ F *ᵥ v = ν • v →
        Module.End.HasEigenvalue (toLin' (starkH E₂ e a₀ F)) ν := fun v ν hv h =>
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]; exact h), hv⟩
    rintro (h | h | h) <;> subst h
    · refine mk _ _ ?_ h1
      intro h0; have := congrFun h0 0; simp [stateSMinusP0] at this
    · refine mk _ _ ?_ h2
      intro h0; have := congrFun h0 0; simp [stateSPlusP0] at this
    · refine mk _ _ ?_ h3
      intro h0; have := congrFun h0 2; simp [state2p1] at this

/-- **AM-04.4 (first-order shifts of any eigenbranch).** -/
theorem stark_branch_derivative (E₂ e a₀ : ℝ) (ψ : ℝ → Fin 4 → ℂ) (ψ' : Fin 4 → ℂ)
    (E : ℝ → ℂ) (E' : ℂ) (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ F : ℝ in 𝓝 0, starkH E₂ e a₀ F *ᵥ ψ F = E F • ψ F)
    (hE0 : E 0 = E₂) (hne : ψ 0 ≠ 0) :
    E' = 3 * e * a₀ ∨ E' = -(3 * e * a₀) ∨ E' = 0 := by
  have h := degenerate_first_order_hasEigenvalue ((E₂ : ℂ) • 1) (starkV e a₀) 1 (E₂ : ℂ) ψ ψ' E E'
    hψ hE heig hE0 (by simp) (one_mulVec _) hne
  have hM : (1 : Matrix (Fin 4) (Fin 4) ℂ) * starkV e a₀ * 1 = starkH 0 e a₀ 1 := by
    simp [starkH]
  rw [hM, stark_spectrum] at h
  push_cast at h
  rcases h with h | h | h
  · left; linear_combination h
  · right; left; linear_combination h
  · right; right; exact h

/-- **AM-04.5 (zeroth-order states are the parabolic combinations).** -/
theorem stark_zeroth_order_states (E₂ e a₀ : ℝ) (hea : e * a₀ ≠ 0) (ψ : ℝ → Fin 4 → ℂ)
    (ψ' : Fin 4 → ℂ) (E : ℝ → ℂ) (E' : ℂ) (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ F : ℝ in 𝓝 0, starkH E₂ e a₀ F *ᵥ ψ F = E F • ψ F)
    (hE0 : E 0 = E₂) :
    (E' = 3 * e * a₀ → ∃ c : ℂ, ψ 0 = c • stateSMinusP0) ∧
      (E' = -(3 * e * a₀) → ∃ c : ℂ, ψ 0 = c • stateSPlusP0) ∧
      (E' = 0 → ∃ c d : ℂ, ψ 0 = c • state2p1 + d • state2pm1) := by
  have h := degenerate_first_order ((E₂ : ℂ) • 1) (starkV e a₀) 1 (E₂ : ℂ) ψ ψ' E E'
    hψ hE heig hE0 (by simp) (one_mulVec _)
  simp only [Matrix.mul_one, Matrix.one_mul, starkV_mulVec] at h
  have c0 := congrFun h 0
  have c1 := congrFun h 1
  have c2 := congrFun h 2
  have c3 := congrFun h 3
  simp at c0 c1 c2 c3
  have hc : (3 * e * a₀ : ℂ) ≠ 0 := by
    have : ((3 * e * a₀ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; intro h0; apply hea; linarith
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have x23 : ψ 0 2 = 0 ∧ ψ 0 3 = 0 := by
      constructor
      · exact c2.resolve_left hc
      · exact c3.resolve_left hc
    have x1 : ψ 0 1 = -ψ 0 0 := mul_left_cancel₀ hc (by linear_combination -c0)
    refine ⟨ψ 0 0 * Real.sqrt 2, ?_⟩
    ext i; fin_cases i <;> simp [stateSMinusP0, x1, x23.1, x23.2]
  · rintro rfl
    have hc' : -(3 * e * a₀ : ℂ) ≠ 0 := neg_ne_zero.mpr hc
    have x23 : ψ 0 2 = 0 ∧ ψ 0 3 = 0 := by
      constructor
      · exact c2.resolve_left hc'
      · exact c3.resolve_left hc'
    have x1 : ψ 0 1 = ψ 0 0 := mul_left_cancel₀ hc (by linear_combination -c0)
    refine ⟨ψ 0 0 * Real.sqrt 2, ?_⟩
    ext i; fin_cases i <;> simp [stateSPlusP0, x1, x23.1, x23.2]
  · rintro rfl
    have he := left_ne_zero_of_mul hea
    have ha := right_ne_zero_of_mul hea
    have x1 : ψ 0 1 = 0 := by
      have := c0; simp at this; tauto
    have x0 : ψ 0 0 = 0 := by
      have := c1; simp at this; tauto
    refine ⟨ψ 0 2, ψ 0 3, ?_⟩
    ext i; fin_cases i <;> simp [state2p1, state2pm1, x0, x1]

end Coelestis.AMOPhysics
