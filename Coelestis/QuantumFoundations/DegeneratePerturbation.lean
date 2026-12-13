import Coelestis.Correlation.LowdinPartitioning
import Coelestis.Correlation.BrillouinWigner
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# QM-07 · Degenerate perturbation theory (proof)

Proofs of the statements in `CoelestisStatements/QuantumFoundations/DegeneratePerturbation.lean`,
under the same names; see that file for the theory, the setting and what is not covered.

**Proof sketch.**
1. Differentiate `(H₀ + λV) ψ(λ) − E(λ) ψ(λ)`, which vanishes near `λ = 0`, at `λ = 0`:
   `H₀ ψ′ + V ψ(0) − E′ ψ(0) − E₀ ψ′ = 0`. Apply `P`; `P H₀ = E₀ P` cancels the `ψ′` terms and
   `P ψ(0) = ψ(0)` turns `P V ψ(0)` into `P V P ψ(0)`.
2. With `Pᴴ = P`, `⟨ψ(0)| P = ⟨ψ(0)|`, so `⟨ψ(0)|P V P|ψ(0)⟩ = ⟨ψ(0)|V|ψ(0)⟩`; for Hermitian `V`
   this is real, so `E′` is real when `ψ(0) ≠ 0`, and Hermitian `PVP` has orthogonal eigenvectors for distinct
   eigenvalues.
3. `E₁ − E₂` has nonzero derivative at `0`, so it is nonzero on a punctured neighbourhood
   (`HasDerivAt.eventually_ne`); equality of the branch values at `0` is not required.
4. Write `H(λ)` in blocks and apply Löwdin's `lowdin_eigenvector_iff` (CR-03.1); the second-order
   form follows from the resolvent identity `bw_resolvent_expansion` (CR-06.5) with `N = 1`.
-/

namespace Coelestis.QuantumFoundations

open Matrix Filter Topology Coelestis.Correlation
open scoped ComplexOrder

/-! ### Auxiliary facts -/

private theorem hasDerivAt_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    {ψ : ℝ → ι → ℂ} {ψ' : ι → ℂ} {t : ℝ} (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s => A *ᵥ ψ s) (A *ᵥ ψ') t := by
  rw [hasDerivAt_pi] at hψ ⊢
  intro i
  simp only [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hψ j).const_mul (A i j)

/-- The derivative of the eigenvalue equation, projected with `P`. -/
private theorem first_order_core {ι : Type*} [Fintype ι] (H₀ V P : Matrix ι ι ℂ) (E₀ : ℂ)
    (ψ : ℝ → ι → ℂ) (ψ' : ι → ℂ) (E : ℝ → ℂ) (E' : ℂ)
    (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ ψ t = E t • ψ t)
    (hE0 : E 0 = E₀) (hP : P * H₀ = E₀ • P) :
    P *ᵥ (V *ᵥ ψ 0) = E' • (P *ᵥ ψ 0) := by
  -- derivative of f t = H₀ ψ t + t • V ψ t - E t • ψ t
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hf : HasDerivAt (fun t : ℝ => H₀ *ᵥ ψ t + (t : ℂ) • (V *ᵥ ψ t) - E t • ψ t)
      (H₀ *ᵥ ψ' + (((0 : ℝ) : ℂ) • (V *ᵥ ψ') + (1 : ℂ) • (V *ᵥ ψ 0)) -
        (E 0 • ψ' + E' • ψ 0)) 0 :=
    ((hasDerivAt_mulVec H₀ hψ).add (hc.smul (hasDerivAt_mulVec V hψ))).sub (hE.smul hψ)
  have hzero : (fun t : ℝ => H₀ *ᵥ ψ t + (t : ℂ) • (V *ᵥ ψ t) - E t • ψ t) =ᶠ[𝓝 0]
      fun _ => (0 : ι → ℂ) := by
    filter_upwards [heig] with t ht
    rw [← ht, add_mulVec, smul_mulVec, sub_self]
  have hd := hf.unique ((hasDerivAt_const (0 : ℝ) (0 : ι → ℂ)).congr_of_eventuallyEq hzero)
  simp only [Complex.ofReal_zero, zero_smul, zero_add, one_smul, hE0] at hd
  have := congrArg (fun w => P *ᵥ w) hd
  simp only [mulVec_sub, mulVec_add, mulVec_smul, mulVec_zero, mulVec_mulVec, hP,
    smul_mulVec] at this
  rw [← sub_eq_zero, mulVec_mulVec, ← this]
  abel

/-! ### 1. First-order secular equation -/

/-- **QM-07.1 (first-order secular equation).** -/
theorem degenerate_first_order {ι : Type*} [Fintype ι] (H₀ V P : Matrix ι ι ℂ) (E₀ : ℂ)
    (ψ : ℝ → ι → ℂ) (ψ' : ι → ℂ) (E : ℝ → ℂ) (E' : ℂ)
    (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ ψ t = E t • ψ t)
    (hE0 : E 0 = E₀) (hP : P * H₀ = E₀ • P) (hψ0 : P *ᵥ ψ 0 = ψ 0) :
    (P * V * P) *ᵥ ψ 0 = E' • ψ 0 := by
  have h := first_order_core H₀ V P E₀ ψ ψ' E E' hψ hE heig hE0 hP
  rw [← mulVec_mulVec, hψ0, ← mulVec_mulVec, h, hψ0]

/-- **QM-07.2 (first-order shifts are eigenvalues of `PVP`).** -/
theorem degenerate_first_order_hasEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ V P : Matrix ι ι ℂ) (E₀ : ℂ)
    (ψ : ℝ → ι → ℂ) (ψ' : ι → ℂ) (E : ℝ → ℂ) (E' : ℂ)
    (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ ψ t = E t • ψ t)
    (hE0 : E 0 = E₀) (hP : P * H₀ = E₀ • P) (hψ0 : P *ᵥ ψ 0 = ψ 0) (hne : ψ 0 ≠ 0) :
    Module.End.HasEigenvalue (toLin' (P * V * P)) E' := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := ψ 0)
  refine ⟨?_, hne⟩
  rw [Module.End.mem_eigenspace_iff]
  show (P * V * P) *ᵥ ψ 0 = E' • ψ 0
  exact degenerate_first_order H₀ V P E₀ ψ ψ' E E' hψ hE heig hE0 hP hψ0

/-- `⟨x| P = ⟨x|` for a self-adjoint `P` with `P x = x`. -/
private theorem star_vecMul_of_mulVec {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (hPH : Pᴴ = P)
    (x : ι → ℂ) (hx : P *ᵥ x = x) : star x ᵥ* P = star x := by
  conv_lhs => rw [← hPH]
  rw [← star_mulVec, hx]

/-- **QM-07.3 (first-order shift as an expectation value).** -/
theorem degenerate_first_order_expectation {ι : Type*} [Fintype ι] (H₀ V P : Matrix ι ι ℂ)
    (E₀ : ℂ) (ψ : ℝ → ι → ℂ) (ψ' : ι → ℂ) (E : ℝ → ℂ) (E' : ℂ)
    (hψ : HasDerivAt ψ ψ' 0) (hE : HasDerivAt E E' 0)
    (heig : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ ψ t = E t • ψ t)
    (hE0 : E 0 = E₀) (hP : P * H₀ = E₀ • P) (hPH : Pᴴ = P) (hψ0 : P *ᵥ ψ 0 = ψ 0) :
    E' * (star (ψ 0) ⬝ᵥ ψ 0) = star (ψ 0) ⬝ᵥ (V *ᵥ ψ 0) := by
  have h := first_order_core H₀ V P E₀ ψ ψ' E E' hψ hE heig hE0 hP
  rw [hψ0] at h
  have : star (ψ 0) ⬝ᵥ (P *ᵥ (V *ᵥ ψ 0)) = star (ψ 0) ⬝ᵥ (E' • ψ 0) := by rw [h]
  rw [dotProduct_mulVec, star_vecMul_of_mulVec P hPH _ hψ0, dotProduct_smul, smul_eq_mul] at this
  exact this.symm

/-- For Hermitian `V`, `⟨x|V|x⟩` is real. -/
private theorem star_expect {ι : Type*} [Fintype ι] (V : Matrix ι ι ℂ) (hV : V.IsHermitian)
    (x : ι → ℂ) : star (star x ⬝ᵥ (V *ᵥ x)) = star x ⬝ᵥ (V *ᵥ x) := by
  conv_rhs => rw [star_dotProduct]
  congr 1
  rw [star_mulVec, hV.eq, ← dotProduct_mulVec]

/-- A first-order shift of a nonzero branch is real (Hermitian `V`). -/
private theorem shift_real {ι : Type*} [Fintype ι] (V : Matrix ι ι ℂ) (hV : V.IsHermitian)
    (x : ι → ℂ) (hx : x ≠ 0) (a : ℂ) (ha : a * (star x ⬝ᵥ x) = star x ⬝ᵥ (V *ᵥ x)) :
    star a = a := by
  have hn : star x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_star_self_eq_zero.mp h)
  have hnr : star (star x ⬝ᵥ x) = star x ⬝ᵥ x := by
    conv_rhs => rw [star_dotProduct]
  have h2 := congrArg star ha
  rw [star_mul', hnr, star_expect V hV, ← ha] at h2
  exact mul_right_cancel₀ hn h2

/-- **QM-07.4 (correct zeroth-order states are orthogonal).** -/
theorem degenerate_zeroth_order_orthogonal {ι : Type*} [Fintype ι] (H₀ V P : Matrix ι ι ℂ)
    (E₀ : ℂ) (hV : V.IsHermitian) (hP : P * H₀ = E₀ • P) (hPH : Pᴴ = P)
    (ψ φ : ℝ → ι → ℂ) (ψ' φ' : ι → ℂ) (E F : ℝ → ℂ) (E' F' : ℂ)
    (hψ : HasDerivAt ψ ψ' 0) (hφ : HasDerivAt φ φ' 0)
    (hE : HasDerivAt E E' 0) (hF : HasDerivAt F F' 0)
    (heigψ : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ ψ t = E t • ψ t)
    (heigφ : ∀ᶠ t : ℝ in 𝓝 0, (H₀ + (t : ℂ) • V) *ᵥ φ t = F t • φ t)
    (hE0 : E 0 = E₀) (hF0 : F 0 = E₀) (hψ0 : P *ᵥ ψ 0 = ψ 0) (hφ0 : P *ᵥ φ 0 = φ 0)
    (hφne : φ 0 ≠ 0) (hdiff : E' ≠ F') :
    star (φ 0) ⬝ᵥ ψ 0 = 0 := by
  have hψe := first_order_core H₀ V P E₀ ψ ψ' E E' hψ hE heigψ hE0 hP
  have hφe := first_order_core H₀ V P E₀ φ φ' F F' hφ hF heigφ hF0 hP
  rw [hψ0] at hψe
  rw [hφ0] at hφe
  have hFr : star F' = F' :=
    shift_real V hV _ hφne F' (degenerate_first_order_expectation H₀ V P E₀ φ φ' F F' hφ hF
      heigφ hF0 hP hPH hφ0)
  -- ⟨φ|P V ψ⟩ computed two ways
  have h1 : star (φ 0) ⬝ᵥ (P *ᵥ (V *ᵥ ψ 0)) = E' * (star (φ 0) ⬝ᵥ ψ 0) := by
    rw [hψe, dotProduct_smul, smul_eq_mul]
  have h2 : star (φ 0) ⬝ᵥ (P *ᵥ (V *ᵥ ψ 0)) = F' * (star (φ 0) ⬝ᵥ ψ 0) := by
    rw [dotProduct_mulVec, star_vecMul_of_mulVec P hPH _ hφ0]
    have : star (φ 0) ⬝ᵥ (V *ᵥ ψ 0) = star (V *ᵥ φ 0) ⬝ᵥ ψ 0 := by
      rw [star_mulVec, hV.eq, dotProduct_mulVec]
    rw [this]
    have hPVφ : star (V *ᵥ φ 0) ⬝ᵥ ψ 0 = star (P *ᵥ (V *ᵥ φ 0)) ⬝ᵥ ψ 0 := by
      rw [star_mulVec P (V *ᵥ φ 0), hPH, ← dotProduct_mulVec, hψ0]
    rw [hPVφ, hφe, star_smul, hFr, smul_dotProduct, smul_eq_mul]
  have h3 : (E' - F') * (star (φ 0) ⬝ᵥ ψ 0) = 0 := by rw [sub_mul, ← h1, ← h2, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hdiff)

/-! ### 2. The degenerate block and lifting of the degeneracy -/

/-- **QM-07.5 (Hamiltonian projected on the degenerate level).** -/
theorem degenerate_block_hamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ V P : Matrix ι ι ℂ) (E₀ : ℂ) (hIdem : P * P = P) (hP : P * H₀ = E₀ • P) (t : ℂ) :
    P * (H₀ + t • V) * P = E₀ • P + t • (P * V * P) := by
  rw [Matrix.mul_add, hP, Matrix.add_mul, Matrix.smul_mul, hIdem, Matrix.mul_smul,
    Matrix.smul_mul]

/-- **QM-07.6 (first-order splitting of the degenerate block).** -/
theorem degenerate_block_splitting {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ V P : Matrix ι ι ℂ) (E₀ : ℂ) (hIdem : P * P = P) (hP : P * H₀ = E₀ • P) (t : ℂ)
    (ht : t ≠ 0) (x y : ι → ℂ) (μ ν : ℂ) (hx : P *ᵥ x = x) (hy : P *ᵥ y = y)
    (hxμ : (P * V * P) *ᵥ x = μ • x) (hyν : (P * V * P) *ᵥ y = ν • y) (hμν : μ ≠ ν) :
    (P * (H₀ + t • V) * P) *ᵥ x = (E₀ + t * μ) • x ∧
      (P * (H₀ + t • V) * P) *ᵥ y = (E₀ + t * ν) • y ∧ E₀ + t * μ ≠ E₀ + t * ν := by
  rw [degenerate_block_hamiltonian H₀ V P E₀ hIdem hP t]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_mulVec, smul_mulVec, smul_mulVec, hx, hxμ, smul_smul, add_smul]
  · rw [add_mulVec, smul_mulVec, smul_mulVec, hy, hyν, smul_smul, add_smul]
  · intro h
    exact hμν (mul_left_cancel₀ ht (add_left_cancel h))

/-- **QM-07.7 (branches with different first-order shifts separate).** -/
theorem degenerate_branches_separate (E F : ℝ → ℂ) (E' F' : ℂ)
    (hE : HasDerivAt E E' 0) (hF : HasDerivAt F F' 0) (hdiff : E' ≠ F') :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), E t ≠ F t := by
  have h := (hE.sub hF).eventually_ne (c := 0) (sub_ne_zero.mpr hdiff)
  filter_upwards [h] with t ht
  intro heq
  apply ht
  rw [Pi.sub_apply, heq, sub_self]

/-! ### 3. Second order: the Löwdin effective Hamiltonian of the degenerate block -/

/-- **QM-07.8 (exact effective-Hamiltonian equation for the degenerate block).** -/
theorem degenerate_effHam_eigenvector_iff {G Q : Type*} [Fintype G] [Fintype Q]
    [DecidableEq G] [DecidableEq Q] (E₀ : ℂ) (D₀ : Matrix Q Q ℂ)
    (V : Matrix (G ⊕ Q) (G ⊕ Q) ℂ) (t E : ℂ)
    (hE : (E • (1 : Matrix Q Q ℂ) - (D₀ + t • V.toBlocks₂₂)).det ≠ 0)
    (x : G → ℂ) (y : Q → ℂ) :
    (fromBlocks (E₀ • (1 : Matrix G G ℂ)) 0 0 D₀ + t • V) *ᵥ Sum.elim x y =
        E • Sum.elim x y ↔
      effHam (E₀ • (1 : Matrix G G ℂ) + t • V.toBlocks₁₁) (t • V.toBlocks₁₂)
          (t • V.toBlocks₂₁) (D₀ + t • V.toBlocks₂₂) E *ᵥ x = E • x ∧
        y = (E • (1 : Matrix Q Q ℂ) - (D₀ + t • V.toBlocks₂₂))⁻¹ *ᵥ
          ((t • V.toBlocks₂₁) *ᵥ x) := by
  have hblk : fromBlocks (E₀ • (1 : Matrix G G ℂ)) 0 0 D₀ + t • V =
      fromBlocks (E₀ • (1 : Matrix G G ℂ) + t • V.toBlocks₁₁) (t • V.toBlocks₁₂)
        (t • V.toBlocks₂₁) (D₀ + t • V.toBlocks₂₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks V]
    rw [fromBlocks_smul, fromBlocks_add, zero_add, zero_add]
  rw [hblk]
  exact lowdin_eigenvector_iff _ _ _ _ E hE x y

/-- **QM-07.9 (second-order effective Hamiltonian with exact remainder).** -/
theorem degenerate_effHam_second_order {G Q : Type*} [Fintype G] [Fintype Q]
    [DecidableEq G] [DecidableEq Q] (E₀ : ℂ) (D₀ : Matrix Q Q ℂ)
    (V : Matrix (G ⊕ Q) (G ⊕ Q) ℂ) (t E : ℂ)
    (hE₀ : (E₀ • (1 : Matrix Q Q ℂ) - D₀).det ≠ 0)
    (hE : (E • (1 : Matrix Q Q ℂ) - (D₀ + t • V.toBlocks₂₂)).det ≠ 0) :
    effHam (E₀ • (1 : Matrix G G ℂ) + t • V.toBlocks₁₁) (t • V.toBlocks₁₂)
        (t • V.toBlocks₂₁) (D₀ + t • V.toBlocks₂₂) E =
      E₀ • (1 : Matrix G G ℂ) + t • V.toBlocks₁₁ +
        t ^ 2 • (V.toBlocks₁₂ * (E₀ • (1 : Matrix Q Q ℂ) - D₀)⁻¹ * V.toBlocks₂₁) +
        t ^ 2 • (V.toBlocks₁₂ * (E₀ • (1 : Matrix Q Q ℂ) - D₀)⁻¹ *
          (t • V.toBlocks₂₂ - (E - E₀) • (1 : Matrix Q Q ℂ)) *
          (E • (1 : Matrix Q Q ℂ) - (D₀ + t • V.toBlocks₂₂))⁻¹ * V.toBlocks₂₁) := by
  have hAW : (E₀ • (1 : Matrix Q Q ℂ) - D₀) -
      (t • V.toBlocks₂₂ - (E - E₀) • (1 : Matrix Q Q ℂ)) =
      E • (1 : Matrix Q Q ℂ) - (D₀ + t • V.toBlocks₂₂) := by
    rw [sub_smul]
    abel
  have hexp := bw_resolvent_expansion (E₀ • (1 : Matrix Q Q ℂ) - D₀)
    (t • V.toBlocks₂₂ - (E - E₀) • (1 : Matrix Q Q ℂ)) hE₀ (hAW ▸ hE) 1
  rw [hAW] at hexp
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Matrix.one_mul, pow_one] at hexp
  unfold effHam
  generalize (E₀ • (1 : Matrix Q Q ℂ) - D₀)⁻¹ = R₀ at hexp ⊢
  generalize t • V.toBlocks₂₂ - (E - E₀) • (1 : Matrix Q Q ℂ) = W at hexp ⊢
  generalize (E • (1 : Matrix Q Q ℂ) - (D₀ + t • V.toBlocks₂₂))⁻¹ = R at hexp ⊢
  have key : t • V.toBlocks₁₂ * R * t • V.toBlocks₂₁ =
      t ^ 2 • (V.toBlocks₁₂ * R₀ * V.toBlocks₂₁) +
        t ^ 2 • (V.toBlocks₁₂ * R₀ * W * R * V.toBlocks₂₁) := by
    conv_lhs => rw [hexp]
    rw [← smul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← pow_two]
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [key, ← add_assoc]

end Coelestis.QuantumFoundations
