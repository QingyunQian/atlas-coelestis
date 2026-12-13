import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger
import Mathlib.Algebra.BigOperators.Intervals

/-!
# QM-08 · Wigner's 2n+1 rule (proof)

Proofs of the statements in `CoelestisStatements/QuantumFoundations/WignerTwoNPlusOne.lean`, under
the same names; definitions and the setting are documented there.

Proof sketch. Write `S p q = ⟨ψ⁽ᵖ⁾|V|ψ⁽ᵠ⁾⟩`, `N k l = ⟨ψ⁽ᵏ⁾|ψ⁽ˡ⁾⟩`.
1. The component `g` of the order-`(m)` equation gives `E⁽ᵐ⁾ = S 0 (m−1)`.
2. Pairing the order-`(q+1)` equation with `⟨ψ⁽ᵖ⁺¹⁾|`, and the complex conjugate of the
   order-`(p+1)` equation paired with `⟨ψ⁽ᵠ⁺¹⁾|` (Hermitian `V`, real `e`), and subtracting, moves
   one order from the ket to the bra:
   `S p (q+1) = S (p+1) q + Σⱼ conj E⁽ʲ⁾ N (p+1−j) (q+1) − Σⱼ E⁽ʲ⁾ N (p+1) (q+1−j)`.
3. Iterating step 2 from `S 0 (p+q)` gives the general split formula, assuming `E⁽ʲ⁾` real for
   `j ≤ p`. With `q = 0` it gives `E⁽ᵐ⁾ = S (m−1) 0 = conj S 0 (m−1) = conj E⁽ᵐ⁾`, so by strong
   induction every `E⁽ᵐ⁾` is real and the reality hypothesis can be dropped.
-/

namespace Coelestis.QuantumFoundations

open Matrix FQChem.StatePrep.PerturbationTheory

/-! ### Definitions -/

/-- **Rayleigh–Schrödinger equations to all orders.** `ψ k` is the order-`k` state correction
`ψ⁽ᵏ⁾` and `E k` the order-`k` energy correction `E⁽ᵏ⁾` of the reference level `g` of
`H(λ) = diagonal e + λ V`, in intermediate normalization:
* `reference`: `ψ⁽⁰⁾ = |g⟩`;
* `normalization`: `⟨g|ψ⁽ᵏ⁾⟩ = 0` for `k ≥ 1`;
* `zeroth`: `E⁽⁰⁾ = e g`;
* `order k`: the coefficient of `λᵏ⁺¹` in `H(λ) ψ(λ) = E(λ) ψ(λ)`, componentwise,
  `e i ψ⁽ᵏ⁺¹⁾ᵢ + (V ψ⁽ᵏ⁾)ᵢ = Σ_{j=0}^{k+1} E⁽ʲ⁾ ψ⁽ᵏ⁺¹⁻ʲ⁾ᵢ`.
The order-0 equation `e i ψ⁽⁰⁾ᵢ = E⁽⁰⁾ ψ⁽⁰⁾ᵢ` follows from the first and third fields. These are
equations for formal power-series coefficients; nothing is said about convergence. Through second
order they are fqchem's `CoefficientEquations` (QM-06), see `rsEquations_coefficientEquations`. -/
structure RSEquations {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ) (V : Matrix ι ι ℂ)
    (g : ι) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) : Prop where
  reference : ψ 0 = Pi.single g 1
  normalization (k : ℕ) : ψ (k + 1) g = 0
  zeroth : E 0 = e g
  order (k : ℕ) (i : ι) : (e i : ℂ) * ψ (k + 1) i + (V *ᵥ ψ k) i =
    ∑ j ∈ Finset.range (k + 2), E j * ψ (k + 1 - j) i

/-- The explicit Rayleigh–Schrödinger state corrections, by recursion on the order:
`ψ⁽⁰⁾ = |g⟩`, `ψ⁽ᵏ⁺¹⁾_g = 0`, and for `i ≠ g`
`ψ⁽ᵏ⁺¹⁾ᵢ = [(V ψ⁽ᵏ⁾)ᵢ − Σ_{j=0}^{k−1} E⁽ʲ⁺¹⁾ ψ⁽ᵏ⁻ʲ⁾ᵢ] / (e g − e i)`, with
`E⁽ʲ⁺¹⁾ = (V ψ⁽ʲ⁾)_g` (`rsEnergy`) written out. This is the reduced-resolvent recursion
`ψ⁽ᵏ⁺¹⁾ = R₀ (V ψ⁽ᵏ⁾ − Σ E⁽ʲ⁺¹⁾ ψ⁽ᵏ⁻ʲ⁾)` with `R₀ = Q (E⁽⁰⁾ − H₀)⁻¹ Q`; at order one it is fqchem's
`firstResponse`. If some `e i = e g` with `i ≠ g`, Lean's convention `x / 0 = 0` still defines
the expression, but it is shown to solve the equations only for a non-degenerate level. -/
noncomputable def rsState {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) : ℕ → ι → ℂ
  | 0 => Pi.single g 1
  | k + 1 => fun i => if i = g then 0 else
      ((V *ᵥ rsState e V g k) i -
        ∑ j : Fin k, (V *ᵥ rsState e V g j) g * rsState e V g (k - j) i) /
        ((e g - e i : ℝ) : ℂ)
termination_by k => k
decreasing_by
  all_goals omega

/-- The explicit Rayleigh–Schrödinger energy corrections: `E⁽⁰⁾ = e g` and
`E⁽ᵏ⁺¹⁾ = ⟨g|V|ψ⁽ᵏ⁾⟩ = (V ψ⁽ᵏ⁾)_g` with `ψ⁽ᵏ⁾ = rsState e V g k`. -/
noncomputable def rsEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) : ℕ → ℂ
  | 0 => e g
  | k + 1 => (V *ᵥ rsState e V g k) g

/-! ### Auxiliary lemmas -/

section Aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega) f, ih, Finset.sum_range_succ]

omit [Fintype ι] [DecidableEq ι] in
private lemma order_sum_split (E : ℕ → ℂ) (ψ : ℕ → ι → ℂ) (k : ℕ) (i : ι) :
    ∑ j ∈ Finset.range (k + 2), E j * ψ (k + 1 - j) i =
      E 0 * ψ (k + 1) i + ∑ j ∈ Finset.range k, E (j + 1) * ψ (k - j) i +
        E (k + 1) * ψ 0 i := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self]
  have : ∑ j ∈ Finset.range k, E (j + 1) * ψ (k + 1 - (j + 1)) i =
      ∑ j ∈ Finset.range k, E (j + 1) * ψ (k - j) i :=
    Finset.sum_congr rfl fun j _ => by congr 2; omega
  rw [this]
  ring

private lemma state_ref {e : ι → ℝ} {V : Matrix ι ι ℂ} {g : ι} {ψ : ℕ → ι → ℂ} {E : ℕ → ℂ}
    (h : RSEquations e V g ψ E) (c : ℕ) : ψ c g = if c = 0 then 1 else 0 := by
  rcases c with _ | c
  · simp [h.reference]
  · simp [h.normalization]

private lemma overlap_zero_left {e : ι → ℝ} {V : Matrix ι ι ℂ} {g : ι} {ψ : ℕ → ι → ℂ}
    {E : ℕ → ℂ} (h : RSEquations e V g ψ E) (c : ℕ) :
    star (ψ 0) ⬝ᵥ ψ (c + 1) = 0 := by
  rw [h.reference]; simp [h.normalization]

private lemma overlap_zero_right {e : ι → ℝ} {V : Matrix ι ι ℂ} {g : ι} {ψ : ℕ → ι → ℂ}
    {E : ℕ → ℂ} (h : RSEquations e V g ψ E) (c : ℕ) :
    star (ψ (c + 1)) ⬝ᵥ ψ 0 = 0 := by
  rw [h.reference]; simp [h.normalization]

/-- `E⁽ᵏ⁺¹⁾ = ⟨g|V|ψ⁽ᵏ⁾⟩`. -/
private lemma energy_succ_component {e : ι → ℝ} {V : Matrix ι ι ℂ} {g : ι} {ψ : ℕ → ι → ℂ}
    {E : ℕ → ℂ} (h : RSEquations e V g ψ E) (k : ℕ) : E (k + 1) = (V *ᵥ ψ k) g := by
  have h1 := h.order k g
  rw [order_sum_split, h.normalization] at h1
  have h2 : ∑ j ∈ Finset.range k, E (j + 1) * ψ (k - j) g = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have : k - j = (k - j - 1) + 1 := by have := Finset.mem_range.mp hj; omega
      rw [this, h.normalization, mul_zero]
  rw [h2, h.reference] at h1
  simpa using h1.symm

private lemma braket_zero_left {e : ι → ℝ} {V : Matrix ι ι ℂ} {g : ι} {ψ : ℕ → ι → ℂ}
    {E : ℕ → ℂ} (h : RSEquations e V g ψ E) (k : ℕ) :
    star (ψ 0) ⬝ᵥ (V *ᵥ ψ k) = E (k + 1) := by
  rw [energy_succ_component h, h.reference]; simp

/-- Pairing of the order-`(k+1)` equation with `⟨ψ⁽ᵃ⁾|`. -/
private lemma pairing {e : ι → ℝ} {V : Matrix ι ι ℂ} {g : ι} {ψ : ℕ → ι → ℂ} {E : ℕ → ℂ}
    (h : RSEquations e V g ψ E) (a k : ℕ) :
    star (ψ a) ⬝ᵥ (fun i => (e i : ℂ) * ψ (k + 1) i) + star (ψ a) ⬝ᵥ (V *ᵥ ψ k) =
      ∑ j ∈ Finset.range (k + 2), E j * (star (ψ a) ⬝ᵥ ψ (k + 1 - j)) := by
  simp only [dotProduct, ← Finset.sum_add_distrib, ← mul_add, h.order, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq ι] in
private lemma star_diag (e : ι → ℝ) (ψ : ℕ → ι → ℂ) (a b : ℕ) :
    star (star (ψ a) ⬝ᵥ (fun i => (e i : ℂ) * ψ b i)) =
      star (ψ b) ⬝ᵥ (fun i => (e i : ℂ) * ψ a i) := by
  simp only [dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (e i : ℂ) = e i from Complex.conj_ofReal _]
  ring

omit [DecidableEq ι] in
private lemma star_braket_V {V : Matrix ι ι ℂ} (hV : V.IsHermitian) (x y : ι → ℂ) :
    star (star x ⬝ᵥ (V *ᵥ y)) = star y ⬝ᵥ (V *ᵥ x) := by
  rw [← star_dotProduct, star_mulVec, hV.eq, dotProduct_mulVec]

omit [DecidableEq ι] in
private lemma star_overlap (x y : ι → ℂ) : star (star x ⬝ᵥ y) = star y ⬝ᵥ x :=
  (star_dotProduct y x).symm

/-- Moving one order from the ket to the bra. -/
private lemma shift {e : ι → ℝ} {V : Matrix ι ι ℂ} {g : ι} {ψ : ℕ → ι → ℂ} {E : ℕ → ℂ}
    (h : RSEquations e V g ψ E) (hV : V.IsHermitian) (p q : ℕ) :
    star (ψ p) ⬝ᵥ (V *ᵥ ψ (q + 1)) =
      star (ψ (p + 1)) ⬝ᵥ (V *ᵥ ψ q) +
        ∑ j ∈ Finset.range (p + 2), star (E j) * (star (ψ (p + 1 - j)) ⬝ᵥ ψ (q + 1)) -
        ∑ j ∈ Finset.range (q + 2), E j * (star (ψ (p + 1)) ⬝ᵥ ψ (q + 1 - j)) := by
  have h1 := pairing h (p + 1) q
  have h2 := congrArg star (pairing h (q + 1) p)
  rw [star_add, star_diag, star_braket_V hV, star_sum] at h2
  simp only [star_mul', star_overlap] at h2
  linear_combination h2 - h1

/-- The general split formula, in `range` form, assuming reality of the low-order energies. -/
private lemma split_range {e : ι → ℝ} {V : Matrix ι ι ℂ} {g : ι} {ψ : ℕ → ι → ℂ} {E : ℕ → ℂ}
    (h : RSEquations e V g ψ E) (hV : V.IsHermitian) (p : ℕ) :
    ∀ q, (∀ j ≤ p, star (E j) = E j) →
      E (p + q + 1) = star (ψ p) ⬝ᵥ (V *ᵥ ψ q) -
        ∑ k ∈ Finset.range p, ∑ l ∈ Finset.range q,
          E (p + q - 1 - k - l) * (star (ψ (k + 1)) ⬝ᵥ ψ (l + 1)) := by
  induction p with
  | zero =>
    intro q _
    simp [braket_zero_left h]
  | succ p ih =>
    intro q hreal
    have hIH := ih (q + 1) fun j hj => hreal j (by omega)
    have hS := shift h hV p q
    set F : ℕ → ℕ → ℂ := fun k l => E (p + q - k - l) * (star (ψ (k + 1)) ⬝ᵥ ψ (l + 1)) with hF
    -- the energy sum in the shift identity
    have hA : ∑ j ∈ Finset.range (p + 2), star (E j) * (star (ψ (p + 1 - j)) ⬝ᵥ ψ (q + 1)) =
        ∑ k ∈ Finset.range p, F k q + E 0 * (star (ψ (p + 1)) ⬝ᵥ ψ (q + 1)) := by
      have e1 : ∑ j ∈ Finset.range (p + 2), star (E j) * (star (ψ (p + 1 - j)) ⬝ᵥ ψ (q + 1)) =
          ∑ j ∈ Finset.range (p + 2),
            (fun j => E (p + 1 - j) * (star (ψ j) ⬝ᵥ ψ (q + 1))) (p + 2 - 1 - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        simp only
        rw [hreal j (by omega), show p + 1 - (p + 2 - 1 - j) = j by omega,
          show p + 2 - 1 - j = p + 1 - j by omega]
      rw [e1, Finset.sum_range_reflect (fun j => E (p + 1 - j) * (star (ψ j) ⬝ᵥ ψ (q + 1))) (p + 2),
        Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [overlap_zero_left h, mul_zero, add_zero, Nat.sub_self, hF]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      congr 2
      omega
    have hB : ∑ j ∈ Finset.range (q + 2), E j * (star (ψ (p + 1)) ⬝ᵥ ψ (q + 1 - j)) =
        ∑ l ∈ Finset.range q, F p l + E 0 * (star (ψ (p + 1)) ⬝ᵥ ψ (q + 1)) := by
      have e1 : ∑ j ∈ Finset.range (q + 2), E j * (star (ψ (p + 1)) ⬝ᵥ ψ (q + 1 - j)) =
          ∑ j ∈ Finset.range (q + 2),
            (fun j => E (q + 1 - j) * (star (ψ (p + 1)) ⬝ᵥ ψ j)) (q + 2 - 1 - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        simp only
        rw [show q + 1 - (q + 2 - 1 - j) = j by omega, show q + 2 - 1 - j = q + 1 - j by omega]
      rw [e1, Finset.sum_range_reflect (fun j => E (q + 1 - j) * (star (ψ (p + 1)) ⬝ᵥ ψ j)) (q + 2),
        Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [overlap_zero_right h, mul_zero, add_zero, Nat.sub_self, hF]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      congr 2
      omega
    have hIHsum : ∑ k ∈ Finset.range p, ∑ l ∈ Finset.range (q + 1),
        E (p + (q + 1) - 1 - k - l) * (star (ψ (k + 1)) ⬝ᵥ ψ (l + 1)) =
        ∑ k ∈ Finset.range p, ∑ l ∈ Finset.range q, F k l + ∑ k ∈ Finset.range p, F k q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_range_succ]
      simp only [hF]
      congr 3
    have hGoalSum : ∑ k ∈ Finset.range (p + 1), ∑ l ∈ Finset.range q,
        E (p + 1 + q - 1 - k - l) * (star (ψ (k + 1)) ⬝ᵥ ψ (l + 1)) =
        ∑ k ∈ Finset.range p, ∑ l ∈ Finset.range q, F k l + ∑ l ∈ Finset.range q, F p l := by
      rw [Finset.sum_range_succ]
      simp only [hF]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        congr 2
        omega
      · refine Finset.sum_congr rfl fun l _ => ?_
        congr 2
        omega
    rw [show p + (q + 1) + 1 = p + 1 + q + 1 by omega, hIHsum, hS, hA, hB] at hIH
    rw [hGoalSum, hIH]
    ring

private lemma energy_real_aux {e : ι → ℝ} {V : Matrix ι ι ℂ} {g : ι} {ψ : ℕ → ι → ℂ}
    {E : ℕ → ℂ} (h : RSEquations e V g ψ E) (hV : V.IsHermitian) (m : ℕ) :
    star (E m) = E m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | q
    · rw [h.zeroth]; exact Complex.conj_ofReal _
    · have h1 := split_range h hV q 0 fun j hj => ih j (by omega)
      simp only [add_zero, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero,
        sub_zero] at h1
      have h0 := braket_zero_left h q
      rw [← h0, star_braket_V hV, h0]
      exact h1.symm

/-- Splitting a sum over the univ into the reference term and the rest. -/
private lemma sum_univ_split (g : ι) (f : ι → ℂ) (hg : f g = 0) :
    ∑ i, f i = ∑ i ∈ Finset.univ.erase g, f i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g), hg, add_zero]

end Aux

/-! ### Existence, uniqueness and the link to QM-06 -/

/-- **QM-08.1 · The recursive corrections solve the Rayleigh–Schrödinger equations.** For a
non-degenerate reference level (`e i ≠ e g` for `i ≠ g`), `rsState`, `rsEnergy` satisfy
`RSEquations` to every order. No Hermiticity is needed here. -/
theorem rsEquations_rsState {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hnd : Nondegenerate e g) :
    RSEquations e V g (rsState e V g) (rsEnergy e V g) := by
  refine ⟨by rw [rsState], fun k => by rw [rsState]; simp, rfl, fun k i => ?_⟩
  rw [order_sum_split]
  have hsum : ∑ j : Fin k, (V *ᵥ rsState e V g j) g * rsState e V g (k - j) i =
      ∑ j ∈ Finset.range k, rsEnergy e V g (j + 1) * rsState e V g (k - j) i :=
    Fin.sum_univ_eq_sum_range (fun j => rsEnergy e V g (j + 1) * rsState e V g (k - j) i) k
  have h0 : rsState e V g 0 = Pi.single g 1 := by rw [rsState]
  have hk : rsState e V g (k + 1) i = if i = g then 0 else
      ((V *ᵥ rsState e V g k) i -
        ∑ j ∈ Finset.range k, rsEnergy e V g (j + 1) * rsState e V g (k - j) i) /
        ((e g - e i : ℝ) : ℂ) := by
    rw [rsState, ← hsum]
  rw [hk, h0]
  by_cases hi : i = g
  · subst hi
    have hz : ∑ j ∈ Finset.range k, rsEnergy e V i (j + 1) * rsState e V i (k - j) i = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have : k - j = (k - j - 1) + 1 := by have := Finset.mem_range.mp hj; omega
        rw [this, rsState]; simp
    rw [hz]
    simp [rsEnergy]
  · have hgap : ((e g - e i : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (hnd i hi).symm
    simp only [hi, ↓reduceIte, Pi.single_apply, mul_zero, add_zero, rsEnergy]
    field_simp
    push_cast
    ring

/-- **QM-08.2 · Uniqueness of the Rayleigh–Schrödinger coefficients.** For a non-degenerate
reference level, every solution of `RSEquations` is the recursive one. -/
theorem rsEquations_unique {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hnd : Nondegenerate e g) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) :
    ψ = rsState e V g ∧ E = rsEnergy e V g := by
  have hψ : ∀ k, ψ k = rsState e V g k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | k
      · rw [h.reference, rsState]
      · funext i
        rw [rsState]
        by_cases hi : i = g
        · subst hi; simp [h.normalization]
        · have hgap : ((e g - e i : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast sub_ne_zero.mpr (hnd i hi).symm
          have ho := h.order k i
          rw [order_sum_split, h.reference, h.zeroth] at ho
          have hsum : ∑ j : Fin k, (V *ᵥ rsState e V g j) g * rsState e V g (k - j) i =
              ∑ j ∈ Finset.range k, E (j + 1) * ψ (k - j) i := by
            rw [← Fin.sum_univ_eq_sum_range (fun j => E (j + 1) * ψ (k - j) i) k]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [energy_succ_component h, ih j (by omega), ih (k - j) (by omega)]
          simp only [hi, ↓reduceIte, hsum, ← ih k (by omega)]
          simp only [Pi.single_apply, hi, ↓reduceIte, mul_zero, add_zero] at ho
          rw [eq_div_iff hgap]
          push_cast
          linear_combination -ho
  refine ⟨funext hψ, funext fun k => ?_⟩
  rcases k with _ | k
  · rw [h.zeroth]; rfl
  · rw [energy_succ_component h, hψ k]; rfl

/-- **QM-08.3 · Agreement with QM-06 through second order.** Any all-order solution, truncated
after second order, solves fqchem's coefficient equations `CoefficientEquations` (QM-06) with
`a = ψ⁽¹⁾`, `b = ψ⁽²⁾`, `E₁ = E⁽¹⁾`, `E₂ = E⁽²⁾`. No hypotheses on `e` or `V`. -/
theorem rsEquations_coefficientEquations {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (h : RSEquations e V g ψ E) :
    CoefficientEquations e V g (ψ 1) (ψ 2) (E 1) (E 2) := by
  refine ⟨h.normalization 0, h.normalization 1, fun i => ?_, fun i => ?_⟩
  · have ho := h.order 0 i
    rw [order_sum_split, h.reference, h.zeroth] at ho
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, mulVec_single_one] at ho
    rw [Pi.single_apply] at ho
    simpa [Matrix.col_apply] using ho
  · have ho := h.order 1 i
    rw [order_sum_split, h.reference, h.zeroth] at ho
    simp only [Finset.range_one, Finset.sum_singleton] at ho
    rw [Pi.single_apply] at ho
    simpa [mulVec, dotProduct, add_assoc] using ho

/-- **QM-08.4 · Low orders in closed form (QM-06).** For a non-degenerate level and Hermitian
`V`, every solution has `E⁽¹⁾ = V_gg`, `ψ⁽¹⁾ = firstResponse` (`V_ig / (e g − e i)` for `i ≠ g`) and
`E⁽²⁾ = quadraticShift = Σ_{i≠g} |V_ig|² / (e g − e i)`, by fqchem's `nondegenerateExpansion`. -/
theorem rsEquations_low_orders {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hnd : Nondegenerate e g) (hV : V.IsHermitian)
    (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (h : RSEquations e V g ψ E) :
    E 1 = V g g ∧ ψ 1 = firstResponse e V g ∧ E 2 = (quadraticShift e V g : ℂ) :=
  (nondegenerateExpansion e V g hnd hV).2 _ _ _ _ (rsEquations_coefficientEquations e V g ψ E h)

/-! ### Wigner's 2n+1 rule -/

/-- **QM-08.5 · Reality of all energy corrections.** For Hermitian `V` every energy correction
of a solution is real: `conj E⁽ᵐ⁾ = E⁽ᵐ⁾`. No non-degeneracy is assumed. -/
theorem rsEquations_energy_real {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) (m : ℕ) :
    star (E m) = E m :=
  energy_real_aux h hV m

/-- **QM-08.6 · Interchange (split) formula.** For Hermitian `V` and every `p, q ≥ 0`,
`E⁽ᵖ⁺ᵠ⁺¹⁾ = ⟨ψ⁽ᵖ⁾|V|ψ⁽ᵠ⁾⟩ − Σ_{k=1}^{p} Σ_{l=1}^{q} E⁽ᵖ⁺ᵠ⁺¹⁻ᵏ⁻ˡ⁾ ⟨ψ⁽ᵏ⁾|ψ⁽ˡ⁾⟩`,
where `⟨x|y⟩ = Σᵢ conj xᵢ yᵢ` (`star x ⬝ᵥ y`). With `p = 0` this is `E⁽ᵐ⁾ = ⟨g|V|ψ⁽ᵐ⁻¹⁾⟩`.
The energies on the right have orders `≤ p + q − 1`. Holds for any solution of `RSEquations`,
non-degenerate or not. -/
theorem wigner_energy_split {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) (p q : ℕ) :
    E (p + q + 1) = star (ψ p) ⬝ᵥ (V *ᵥ ψ q) -
      ∑ k ∈ Finset.Icc 1 p, ∑ l ∈ Finset.Icc 1 q,
        E (p + q + 1 - k - l) * (star (ψ k) ⬝ᵥ ψ l) := by
  rw [split_range h hV p q fun j _ => energy_real_aux h hV j, sum_Icc_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_Icc_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 2
  omega

/-- **QM-08.7 · Wigner's 2n+1 rule, odd orders.** For Hermitian `V`,
`E⁽²ⁿ⁺¹⁾ = ⟨ψ⁽ⁿ⁾|V|ψ⁽ⁿ⁾⟩ − Σ_{k=1}^{n} Σ_{l=1}^{n} E⁽²ⁿ⁺¹⁻ᵏ⁻ˡ⁾ ⟨ψ⁽ᵏ⁾|ψ⁽ˡ⁾⟩`:
the energy of order `2n+1` uses only `ψ⁽⁰⁾, …, ψ⁽ⁿ⁾` and energies of order `≤ 2n − 1`. -/
theorem wigner_two_n_plus_one {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) (n : ℕ) :
    E (2 * n + 1) = star (ψ n) ⬝ᵥ (V *ᵥ ψ n) -
      ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
        E (2 * n + 1 - k - l) * (star (ψ k) ⬝ᵥ ψ l) := by
  rw [show 2 * n + 1 = n + n + 1 by ring]
  exact wigner_energy_split e V g hV ψ E h n n

/-- **QM-08.8 · Wigner's rule, even orders.** For Hermitian `V`,
`E⁽²ⁿ⁺²⁾ = ⟨ψ⁽ⁿ⁾|V|ψ⁽ⁿ⁺¹⁾⟩ − Σ_{k=1}^{n} Σ_{l=1}^{n+1} E⁽²ⁿ⁺²⁻ᵏ⁻ˡ⁾ ⟨ψ⁽ᵏ⁾|ψ⁽ˡ⁾⟩`:
the energy of order `2m` (`m = n + 1`) uses only `ψ⁽⁰⁾, …, ψ⁽ᵐ⁾` (the `2n` rule). -/
theorem wigner_two_n_plus_two {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) (n : ℕ) :
    E (2 * n + 2) = star (ψ n) ⬝ᵥ (V *ᵥ ψ (n + 1)) -
      ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 (n + 1),
        E (2 * n + 2 - k - l) * (star (ψ k) ⬝ᵥ ψ l) := by
  rw [show 2 * n + 2 = n + (n + 1) + 1 by ring]
  exact wigner_energy_split e V g hV ψ E h n (n + 1)

/-- **QM-08.9 · Third-order energy from the first-order state (n = 1).** For Hermitian `V`,
`E⁽³⁾ = ⟨ψ⁽¹⁾|V|ψ⁽¹⁾⟩ − E⁽¹⁾ ⟨ψ⁽¹⁾|ψ⁽¹⁾⟩ = ⟨ψ⁽¹⁾|V − E⁽¹⁾|ψ⁽¹⁾⟩`. -/
theorem wigner_third_order {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ)
    (h : RSEquations e V g ψ E) :
    E 3 = star (ψ 1) ⬝ᵥ (V *ᵥ ψ 1) - E 1 * (star (ψ 1) ⬝ᵥ ψ 1) := by
  have := wigner_two_n_plus_one e V g hV ψ E h 1
  simpa using this

/-- **QM-08.10 · The states through order n determine the energies through order 2n+1.** For
Hermitian `V`, two solutions of `RSEquations` (same `e`, `V`, `g`) whose state corrections agree
through order `n` have the same energy corrections through order `2n + 1`. Under non-degeneracy
this also follows from uniqueness (QM-08.2); it is stated without that hypothesis. -/
theorem wigner_energy_determined {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hV : V.IsHermitian) (ψ ψ' : ℕ → ι → ℂ) (E E' : ℕ → ℂ)
    (h : RSEquations e V g ψ E) (h' : RSEquations e V g ψ' E') (n : ℕ)
    (hψ : ∀ k ≤ n, ψ k = ψ' k) :
    ∀ m ≤ 2 * n + 1, E m = E' m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases m with _ | r
    · rw [h.zeroth, h'.zeroth]
    · set p := r / 2
      set q := r - r / 2
      have hr : r + 1 = p + q + 1 := by omega
      have hp : p ≤ n := by omega
      have hq : q ≤ n := by omega
      rw [hr, wigner_energy_split e V g hV ψ E h p q, wigner_energy_split e V g hV ψ' E' h' p q,
        hψ p hp, hψ q hq]
      congr 1
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
      have hk' := Finset.mem_Icc.mp hk
      have hl' := Finset.mem_Icc.mp hl
      rw [ih _ (by omega) (by omega), hψ k (by omega), hψ l (by omega)]

/-- **QM-08.11 · Third-order energy as a sum over states.** For a non-degenerate level and
Hermitian `V`, every solution has the textbook third-order energy
`E⁽³⁾ = Σ_{m,n≠g} V_gm V_mn V_ng / ((e g − e m)(e g − e n)) − V_gg Σ_{n≠g} |V_ng|² / (e g − e n)²`. -/
theorem thirdOrder_sumOverStates {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (V : Matrix ι ι ℂ) (g : ι) (hnd : Nondegenerate e g) (hV : V.IsHermitian)
    (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (h : RSEquations e V g ψ E) :
    E 3 = ∑ m ∈ Finset.univ.erase g, ∑ n ∈ Finset.univ.erase g,
        V g m * V m n * V n g / (((e g - e m : ℝ) : ℂ) * ((e g - e n : ℝ) : ℂ)) -
      V g g * ∑ n ∈ Finset.univ.erase g,
        (Complex.normSq (V n g) : ℂ) / ((e g - e n : ℝ) : ℂ) ^ 2 := by
  obtain ⟨hE1, hψ1, -⟩ := rsEquations_low_orders e V g hnd hV ψ E h
  rw [wigner_third_order e V g hV ψ E h, hE1, hψ1]
  have hstar : ∀ m, m ≠ g → star (firstResponse e V g m) = V g m / ((e g - e m : ℝ) : ℂ) := by
    intro m hm
    simp only [firstResponse, hm, ↓reduceIte, star_div₀, hV.apply]
    rw [show star ((e g - e m : ℝ) : ℂ) = ((e g - e m : ℝ) : ℂ) from Complex.conj_ofReal _]
  have hval : ∀ m, m ≠ g → firstResponse e V g m = V m g / ((e g - e m : ℝ) : ℂ) := by
    intro m hm; simp [firstResponse, hm]
  congr 1
  · simp only [dotProduct, Pi.star_apply, mulVec]
    rw [sum_univ_split g _ (by simp [firstResponse])]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.ne_of_mem_erase hm
    rw [hstar m hm', Finset.mul_sum, sum_univ_split g _ (by simp [firstResponse])]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hval n (Finset.ne_of_mem_erase hn)]
    ring
  · congr 1
    simp only [dotProduct, Pi.star_apply]
    rw [sum_univ_split g _ (by simp [firstResponse])]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.ne_of_mem_erase hn
    rw [hstar n hn', hval n hn', Complex.normSq_eq_conj_mul_self, ← hV.apply g n,
      ← Complex.star_def]
    ring

end Coelestis.QuantumFoundations
