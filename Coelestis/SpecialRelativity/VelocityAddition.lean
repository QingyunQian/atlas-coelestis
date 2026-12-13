import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.LinearAlgebra.Matrix.Notation
import Physlib.Relativity.LorentzGroup.Boosts.Basic

/-!
# SR-02 · Relativistic velocity addition and additivity of rapidity (proof)

Proof of the statements in `CoelestisStatements/SpecialRelativity/VelocityAddition.lean`, under the
same names. Velocities are in units of `c` (`β = v / c`); collinear boosts along one spatial axis.

Proof sketch:
1. `tanh (a + b) = (tanh a + tanh b) / (1 + tanh a tanh b)` from the addition formulas for `sinh`
   and `cosh` (`cosh` is positive).
2. Every `|β| < 1` is `tanh` of its rapidity `artanh β` (Mathlib `Real.tanh_artanh`), so the
   velocity-addition law is the image of `+` under `tanh`: closure (`|tanh| < 1`), additivity of
   rapidity (`Real.artanh_tanh`), commutativity, associativity, identity and inverse follow.
3. Physlib's Lorentz factor satisfies `γ (tanh η) = cosh η` (`LorentzGroup.γ_tanh`), so a boost of
   speed `tanh η` has entries `cosh η`, `-sinh η`, and the product of two such matrices is the
   rapidity-sum matrix by the `cosh`/`sinh` addition formulas.
4. For Physlib's boosts `LorentzGroup.boost i β` in `d` spatial dimensions, the product is computed
   entry by entry from Physlib's entry lemmas, with
   `γ(β₁ ⊕ β₂) = γ β₁ γ β₂ (1 + β₁β₂)` and `γ(β₁ ⊕ β₂)(β₁ ⊕ β₂) = γ β₁ γ β₂ (β₁ + β₂)`.

Catalogue id SR-02 (propositions SR-02.1 … SR-02.12).
-/

namespace Coelestis.SpecialRelativity

open Matrix LorentzGroup

/-- Relativistic (collinear) velocity addition, in units of `c`:
`β₁ ⊕ β₂ = (β₁ + β₂) / (1 + β₁ β₂)`. -/
noncomputable def velAdd (β₁ β₂ : ℝ) : ℝ := (β₁ + β₂) / (1 + β₁ * β₂)

/-- The boost matrix in 1+1 dimensions (time, then the boost axis), with Physlib's Lorentz factor
`LorentzGroup.γ β = 1 / √(1 - β²)` and Physlib's sign convention:
`Λ(β) = [[γ, -γβ], [-γβ, γ]]`. -/
noncomputable def boostMatrix (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ β, -γ β * β; -γ β * β, γ β]

/-- The boost matrix written with the rapidity `η`: `[[cosh η, -sinh η], [-sinh η, cosh η]]`. -/
noncomputable def rapidityBoost (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh η, -Real.sinh η; -Real.sinh η, Real.cosh η]

/-- **SR-02.1 · `tanh` addition formula.** `tanh (a + b) = tanh a ⊕ tanh b`. -/
theorem tanh_add_eq_velAdd (a b : ℝ) :
    Real.tanh (a + b) = velAdd (Real.tanh a) (Real.tanh b) := by
  have ha := (Real.cosh_pos a).ne'
  have hb := (Real.cosh_pos b).ne'
  have hab : Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b ≠ 0 := by
    rw [← Real.cosh_add]; exact (Real.cosh_pos _).ne'
  have hnum : Real.sinh a / Real.cosh a + Real.sinh b / Real.cosh b =
      (Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b) / (Real.cosh a * Real.cosh b) := by
    field_simp
  have hden : 1 + Real.sinh a / Real.cosh a * (Real.sinh b / Real.cosh b) =
      (Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b) / (Real.cosh a * Real.cosh b) := by
    field_simp
  unfold velAdd
  simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
  rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero ha hb)]

/-- Auxiliary: a speed below `c` is the `tanh` of its rapidity. -/
private lemma tanh_artanh_of_abs_lt {β : ℝ} (hβ : |β| < 1) : Real.tanh (Real.artanh β) = β :=
  Real.tanh_artanh (abs_lt.mp hβ)

/-- Auxiliary: `β₁ ⊕ β₂ = tanh (artanh β₁ + artanh β₂)`. -/
private lemma velAdd_eq_tanh {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    velAdd β₁ β₂ = Real.tanh (Real.artanh β₁ + Real.artanh β₂) := by
  rw [tanh_add_eq_velAdd, tanh_artanh_of_abs_lt h₁, tanh_artanh_of_abs_lt h₂]

/-- **SR-02.2 · The speed of light is not exceeded.** If `|β₁| < 1` and `|β₂| < 1`, then
`|β₁ ⊕ β₂| < 1`. -/
theorem abs_velAdd_lt_one {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    |velAdd β₁ β₂| < 1 := by
  rw [velAdd_eq_tanh h₁ h₂]; exact Real.abs_tanh_lt_one _

/-- **SR-02.3 · Rapidities add.** With rapidity `η = artanh β`,
`artanh (β₁ ⊕ β₂) = artanh β₁ + artanh β₂` for `|β₁|, |β₂| < 1`. -/
theorem artanh_velAdd {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    Real.artanh (velAdd β₁ β₂) = Real.artanh β₁ + Real.artanh β₂ := by
  rw [velAdd_eq_tanh h₁ h₂, Real.artanh_tanh]

/-- **SR-02.4 · The boost in rapidity form.** `Λ(tanh η) = [[cosh η, -sinh η], [-sinh η, cosh η]]`. -/
theorem boostMatrix_tanh (η : ℝ) : boostMatrix (Real.tanh η) = rapidityBoost η := by
  have hc : Real.cosh η * Real.tanh η = Real.sinh η := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos η).ne']
  unfold boostMatrix rapidityBoost
  rw [γ_tanh, neg_mul, hc]

/-- **SR-02.5 · Rapidity boosts compose additively.** `Λ_η₁ Λ_η₂ = Λ_(η₁ + η₂)`. -/
theorem rapidityBoost_mul (η₁ η₂ : ℝ) :
    rapidityBoost η₁ * rapidityBoost η₂ = rapidityBoost (η₁ + η₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rapidityBoost, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring

/-- **SR-02.6 · Composition of collinear boosts (1+1 dimensions).** For `|β₁|, |β₂| < 1`,
`Λ(β₁) Λ(β₂) = Λ(β₁ ⊕ β₂)`. -/
theorem boostMatrix_mul {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    boostMatrix β₁ * boostMatrix β₂ = boostMatrix (velAdd β₁ β₂) := by
  conv_lhs => rw [← tanh_artanh_of_abs_lt h₁, ← tanh_artanh_of_abs_lt h₂]
  rw [boostMatrix_tanh, boostMatrix_tanh, rapidityBoost_mul, velAdd_eq_tanh h₁ h₂,
    boostMatrix_tanh]

/-- Auxiliary: `γ(β₁ ⊕ β₂) = γ β₁ γ β₂ (1 + β₁ β₂)`. -/
private lemma γ_velAdd {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    γ (velAdd β₁ β₂) = γ β₁ * γ β₂ * (1 + β₁ * β₂) := by
  obtain ⟨a, rfl⟩ : ∃ a, Real.tanh a = β₁ := ⟨_, tanh_artanh_of_abs_lt h₁⟩
  obtain ⟨b, rfl⟩ : ∃ b, Real.tanh b = β₂ := ⟨_, tanh_artanh_of_abs_lt h₂⟩
  rw [← tanh_add_eq_velAdd, γ_tanh, γ_tanh, γ_tanh, Real.cosh_add,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne', (Real.cosh_pos b).ne']

/-- Auxiliary: `γ(β₁ ⊕ β₂) (β₁ ⊕ β₂) = γ β₁ γ β₂ (β₁ + β₂)`. -/
private lemma γ_mul_velAdd {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
    γ (velAdd β₁ β₂) * velAdd β₁ β₂ = γ β₁ * γ β₂ * (β₁ + β₂) := by
  have hd : 0 < 1 + β₁ * β₂ := by
    have hp : |β₁ * β₂| < 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg β₁, abs_nonneg β₂]
    linarith [(abs_lt.mp hp).1]
  rw [γ_velAdd h₁ h₂]
  unfold velAdd
  field_simp

/-- **SR-02.7 · Composition of collinear boosts in Physlib's Lorentz group.** For Physlib's boosts
`LorentzGroup.boost i β` along the same spatial axis `i` (any number `d` of spatial dimensions),
`boost i β₁ * boost i β₂ = boost i (β₁ ⊕ β₂)`. -/
theorem boost_mul_boost {d : ℕ} (i : Fin d) {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1)
    (h : |velAdd β₁ β₂| < 1) :
    boost i β₁ h₁ * boost i β₂ h₂ = boost i (velAdd β₁ β₂) h := by
  have hγ := γ_velAdd h₁ h₂
  have hγv := γ_mul_velAdd h₁ h₂
  apply Subtype.ext
  ext j k
  rw [lorentzGroupIsGroup_mul_coe, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rcases j with j | j
  · obtain rfl := Subsingleton.elim j 0
    rw [Fintype.sum_eq_single i (fun m hm => by simp [boost_inl_0_inr_other h₁ hm])]
    rcases k with k | k
    · obtain rfl := Subsingleton.elim k 0
      simp only [boost_inl_0_inl_0, boost_inl_0_inr_self, boost_inr_self_inl_0]
      linear_combination -hγ
    · by_cases hk : k = i
      · subst hk
        simp only [boost_inl_0_inl_0, boost_inl_0_inr_self, boost_inr_self_inr_self]
        linear_combination hγv
      · simp [boost_inl_0_inr_other h₂ hk, boost_inr_self_inr_other h₂ hk,
          boost_inl_0_inr_other h hk]
  · by_cases hj : j = i
    · subst hj
      rw [Fintype.sum_eq_single j (fun m hm => by simp [boost_inr_self_inr_other h₁ hm])]
      rcases k with k | k
      · obtain rfl := Subsingleton.elim k 0
        simp only [boost_inr_self_inl_0, boost_inl_0_inl_0, boost_inr_self_inr_self]
        linear_combination hγv
      · by_cases hk : k = j
        · subst hk
          simp only [boost_inr_self_inl_0, boost_inl_0_inr_self, boost_inr_self_inr_self]
          linear_combination -hγ
        · simp [boost_inl_0_inr_other h₂ hk, boost_inr_self_inr_other h₂ hk,
            boost_inr_self_inr_other h hk]
    · rw [Fintype.sum_eq_single j (fun m hm => by
        simp [boost_inr_other_inr h₁ hj, Ne.symm hm])]
      rcases k with k | k
      · obtain rfl := Subsingleton.elim k 0
        simp [boost_inr_other_inl_0 h₁ hj, boost_inr_other_inl_0 h₂ hj,
          boost_inr_other_inl_0 h hj, boost_inr_other_inr h₁ hj]
      · simp [boost_inr_other_inl_0 h₁ hj, boost_inr_other_inr h₁ hj,
          boost_inr_other_inr h₂ hj, boost_inr_other_inr h hj]

/-- **SR-02.8 · The speed of light is invariant.** Composing light speed `1` with any velocity
`β ≠ -1` gives light speed: `1 ⊕ β = 1` and `β ⊕ 1 = 1`. -/
theorem velAdd_one {β : ℝ} (hβ : β ≠ -1) : velAdd 1 β = 1 ∧ velAdd β 1 = 1 := by
  have h : 1 + β ≠ 0 := fun h => hβ (by linarith)
  unfold velAdd
  constructor
  · rw [one_mul, add_comm 1 β, div_self (by rwa [add_comm])]
  · rw [mul_one, add_comm β 1, div_self h]

/-- **SR-02.9 · Velocity addition is commutative.** -/
theorem velAdd_comm (β₁ β₂ : ℝ) : velAdd β₁ β₂ = velAdd β₂ β₁ := by
  unfold velAdd; rw [add_comm β₁, mul_comm β₁]

/-- **SR-02.10 · Group laws of velocity addition.** For speeds below `c`, `⊕` is associative, `0`
(rest) is its identity and `-β` is the inverse of `β`; with closure (SR-02.2) and commutativity
(SR-02.9), `({β | |β| < 1}, ⊕)` is an abelian group. -/
theorem velAdd_group_laws {β₁ β₂ β₃ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) (h₃ : |β₃| < 1) :
    velAdd (velAdd β₁ β₂) β₃ = velAdd β₁ (velAdd β₂ β₃) ∧
    velAdd 0 β₁ = β₁ ∧ velAdd (-β₁) β₁ = 0 := by
  refine ⟨?_, by simp [velAdd], by simp [velAdd]⟩
  rw [velAdd_eq_tanh (abs_velAdd_lt_one h₁ h₂) h₃, velAdd_eq_tanh h₁ (abs_velAdd_lt_one h₂ h₃),
    artanh_velAdd h₁ h₂, artanh_velAdd h₂ h₃, add_assoc]

/-- **SR-02.11 · `tanh` is a group isomorphism `(ℝ, +) ≅ ({β | |β| < 1}, ⊕)`.** `tanh` maps the
rapidity line bijectively onto the speeds below `c` and turns addition of rapidities into
relativistic velocity addition. -/
theorem tanh_isomorphism :
    Set.BijOn Real.tanh Set.univ {β : ℝ | |β| < 1} ∧
    ∀ a b : ℝ, Real.tanh (a + b) = velAdd (Real.tanh a) (Real.tanh b) := by
  refine ⟨?_, tanh_add_eq_velAdd⟩
  have hset : {β : ℝ | |β| < 1} = Set.Ioo (-1) 1 := by
    ext β; simp [abs_lt]
  rw [hset]; exact Real.tanh_bijOn

/-- **SR-02.12 · The 1+1 boost matrix is the time/axis block of Physlib's boost.** Restricting
Physlib's `LorentzGroup.boost i β` to the time coordinate and the boost axis `i` gives `Λ(β)`. -/
theorem boost_submatrix_eq_boostMatrix {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) :
    (boost i β hβ).1.submatrix ![Sum.inl 0, Sum.inr i] ![Sum.inl 0, Sum.inr i] = boostMatrix β := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [boostMatrix]

end Coelestis.SpecialRelativity
