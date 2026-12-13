import Coelestis.CriticalPhenomena.FiniteIsing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Griffiths (GKS) correlation inequalities for ferromagnetic Ising models (CP-12)

A configuration of `N` Ising spins assigns `true` (spin +1) or `false` (spin −1) to each site
`i : Fin N`, as in CP-02. For a set of sites `A`, the multi-spin product is
`σ_A = ∏_{i ∈ A} σ_i` (with `σ_∅ = 1`). Couplings `J_A`, one real number for every subset
`A ⊆ Fin N`, give the Boltzmann weight `w(σ) = exp(Σ_A J_A σ_A)`, the partition function
`Z = Σ_σ w(σ)` and the expectation `⟨f⟩ = Σ_σ f(σ) w(σ) / Z`. Each `J_A` already includes the
inverse temperature (`J_A = β × coupling`). Singletons `A = {i}` are external fields, pairs
`A = {i, j}` are exchange bonds, and larger sets are multi-spin interactions. The model is
*ferromagnetic* when every `J_A ≥ 0`.

* **GKS-I** (Griffiths 1967; Kelly and Sherman 1968), `gks_first`: if all `J_A ≥ 0`, then
  `⟨σ_B⟩ ≥ 0` for every set `B`.
* **GKS-II**, `gks_second`: if all `J_A ≥ 0`, then `⟨σ_B σ_C⟩ ≥ ⟨σ_B⟩⟨σ_C⟩` for all `B`, `C`.
* The same two inequalities for the finite-graph Ising model of CP-02 (uniform exchange `J` on
  the edges of a simple graph, uniform field `h`, weight `exp(-β E)`), when `β ≥ 0`, `J ≥ 0`
  and `h ≥ 0`: `ising_gks_first`, `ising_gks_second`, and the special cases `⟨σ_i⟩ ≥ 0` and
  `⟨σ_i σ_j⟩ ≥ 0` (`ising_spin_correlations_nonneg`). CP-02 has no subset couplings, so the
  general model above is a separate definition; its energy is rewritten as such a sum.

Proof sketch. Because `σ_A² = 1`, `exp(J σ_A) = cosh J + σ_A sinh J`, a combination of `σ_∅`
and `σ_A` with nonnegative coefficients when `J ≥ 0`. Products of such combinations stay such
combinations, since `σ_A σ_C = σ_{A Δ C}`; so `w = ∏_A exp(J_A σ_A)` is one, and no power series
is needed. Finally `Σ_σ σ_C = ∏_i Σ_{σ_i = ±1} (σ_i or 1)` is `2^N` for `C = ∅` and `0`
otherwise, hence `Σ_σ σ_B w(σ) ≥ 0`. GKS-II uses duplicate variables: with a second copy
`τ = σ·u` (spinwise product), `Z Σ σ_Bσ_C w − (Σ σ_B w)(Σ σ_C w)` becomes
`Σ_u (1 − u_C) Σ_σ σ_{B Δ C} exp(Σ_A J_A (1 + u_A) σ_A)`, and each inner sum is nonnegative by
the GKS-I argument with the nonnegative couplings `J_A (1 + u_A)`.

Not covered: the infinite-volume limit and its monotonicity consequences; couplings of mixed
sign; spins other than ±1 (the Kelly–Sherman generalisations to other single-spin measures);
the GHS and FKG inequalities. The phasetr `ising-model` Lean library also contains GKS, but it
has no licence and is not vendored, so this proof is written directly.
-/

set_option autoImplicit false

open scoped BigOperators symmDiff

namespace Coelestis.CriticalPhenomena

open CondensedMatter

variable {N : ℕ}

/-- The multi-spin product `σ_A = ∏_{i ∈ A} σ_i`, with `σ_i = ±1`; `σ_∅ = 1`. -/
noncomputable def spinProduct (A : Finset (Fin N)) (σ : Fin N → Bool) : ℝ :=
  ∏ i ∈ A, IsingModel.spin (σ i)

/-- The Boltzmann weight `exp(Σ_A J_A σ_A)` of the multi-spin Ising model. -/
noncomputable def gksWeight (J : Finset (Fin N) → ℝ) (σ : Fin N → Bool) : ℝ :=
  Real.exp (∑ A, J A * spinProduct A σ)

/-- The partition function `Z = Σ_σ exp(Σ_A J_A σ_A)`. -/
noncomputable def gksPartition (J : Finset (Fin N) → ℝ) : ℝ :=
  ∑ σ, gksWeight J σ

/-- The Gibbs expectation `⟨f⟩ = Σ_σ f(σ) exp(Σ_A J_A σ_A) / Z`. -/
noncomputable def gksExpect (J : Finset (Fin N) → ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ σ, f σ * gksWeight J σ) / gksPartition J

/-! ## Spin-product algebra -/

private theorem spin_mul_self (b : Bool) : IsingModel.spin b * IsingModel.spin b = 1 := by
  cases b <;> norm_num [IsingModel.spin]

private theorem spinProduct_eq_prod_ite (A : Finset (Fin N)) (σ : Fin N → Bool) :
    spinProduct A σ = ∏ i, if i ∈ A then IsingModel.spin (σ i) else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  rfl

private theorem spinProduct_mul (A C : Finset (Fin N)) (σ : Fin N → Bool) :
    spinProduct A σ * spinProduct C σ = spinProduct (A ∆ C) σ := by
  simp only [spinProduct_eq_prod_ite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hA : i ∈ A <;> by_cases hC : i ∈ C <;>
    simp [hA, hC, Finset.mem_symmDiff, spin_mul_self]

private theorem spinProduct_sq (A : Finset (Fin N)) (σ : Fin N → Bool) :
    spinProduct A σ = 1 ∨ spinProduct A σ = -1 := by
  have hAbs : |spinProduct A σ| = 1 := by
    rw [spinProduct, Finset.abs_prod]
    simp
  rcases abs_eq (zero_le_one) |>.mp hAbs with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- `Σ_σ σ_C` is `2^N` for `C = ∅` and `0` otherwise; in particular it is nonnegative. -/
private theorem sum_spinProduct_nonneg (C : Finset (Fin N)) :
    0 ≤ ∑ σ : Fin N → Bool, spinProduct C σ := by
  simp only [spinProduct_eq_prod_ite]
  rw [← Fintype.prod_sum (fun i b => if i ∈ C then IsingModel.spin b else 1)]
  refine Finset.prod_nonneg fun i _ => ?_
  by_cases hC : i ∈ C <;> simp [hC, IsingModel.spin]

/-! ## Nonnegative combinations of spin products -/

/-- `f` is a nonnegative linear combination of spin products. -/
private def PosComb (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (A : ι → Finset (Fin N)),
    (∀ k, 0 ≤ c k) ∧ ∀ σ, f σ = ∑ k, c k * spinProduct (A k) σ

private theorem PosComb.one : PosComb (1 : (Fin N → Bool) → ℝ) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => ∅, fun _ => zero_le_one, fun σ => by
    simp [spinProduct]⟩

private theorem PosComb.mul {f g : (Fin N → Bool) → ℝ} (hf : PosComb f) (hg : PosComb g) :
    PosComb (f * g) := by
  obtain ⟨ι, hι, c, A, hc, hfc⟩ := hf
  obtain ⟨κ, hκ, d, B, hd, hgd⟩ := hg
  refine ⟨ι × κ, inferInstance, fun p => c p.1 * d p.2, fun p => A p.1 ∆ B p.2,
    fun p => mul_nonneg (hc p.1) (hd p.2), fun σ => ?_⟩
  rw [Pi.mul_apply, hfc, hgd, Finset.sum_mul_sum, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← spinProduct_mul]
  ring

private theorem PosComb.exp (K : ℝ) (hK : 0 ≤ K) (A : Finset (Fin N)) :
    PosComb (fun σ => Real.exp (K * spinProduct A σ)) := by
  refine ⟨Bool, inferInstance, fun b => if b then Real.sinh K else Real.cosh K,
    fun b => if b then A else ∅, fun b => ?_, fun σ => ?_⟩
  · cases b
    · exact (Real.cosh_pos K).le
    · exact Real.sinh_nonneg_iff.mpr hK
  · rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    have hEmpty : spinProduct (∅ : Finset (Fin N)) σ = 1 := by simp [spinProduct]
    rw [hEmpty]
    rcases spinProduct_sq A σ with h | h <;> rw [h]
    · rw [mul_one, Real.cosh_eq, Real.sinh_eq]; ring
    · rw [mul_neg_one, Real.cosh_eq, Real.sinh_eq]; ring

/-- Key positivity: for nonnegative couplings on any finite family of spin products,
`Σ_σ σ_B exp(Σ_k K_k σ_{A_k}) ≥ 0`. -/
private theorem sum_mul_exp_nonneg {ι : Type} [Fintype ι] (A : ι → Finset (Fin N)) (K : ι → ℝ)
    (hK : ∀ k, 0 ≤ K k) (B : Finset (Fin N)) :
    0 ≤ ∑ σ, spinProduct B σ * Real.exp (∑ k, K k * spinProduct (A k) σ) := by
  have hPos : PosComb (fun σ => Real.exp (∑ k, K k * spinProduct (A k) σ)) := by
    have hEq : (fun σ => Real.exp (∑ k, K k * spinProduct (A k) σ)) =
        ∏ k, (fun σ => Real.exp (K k * spinProduct (A k) σ)) := by
      funext σ
      rw [Finset.prod_apply, Real.exp_sum]
    rw [hEq]
    exact Finset.prod_induction _ PosComb (fun _ _ => PosComb.mul) PosComb.one
      (fun k _ => PosComb.exp (K k) (hK k) (A k))
  obtain ⟨κ, hκ, c, C, hc, hfc⟩ := hPos
  simp only [hfc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ => ?_
  have hTerm : ∀ σ : Fin N → Bool, spinProduct B σ * (c k * spinProduct (C k) σ) =
      c k * spinProduct (B ∆ C k) σ := by
    intro σ
    rw [← spinProduct_mul]
    ring
  simp only [hTerm, ← Finset.mul_sum]
  exact mul_nonneg (hc k) (sum_spinProduct_nonneg _)

/-! ## Duplicate variables -/

-- For fixed `σ`, `u ↦ σ·u` (spinwise product) is a bijection of configurations.
private def flipBy (σ : Fin N → Bool) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun u i := xor (σ i) (!u i)
  invFun τ i := !(xor (σ i) (τ i))
  left_inv u := by funext i; dsimp only; cases σ i <;> cases u i <;> rfl
  right_inv τ := by funext i; dsimp only; cases σ i <;> cases τ i <;> rfl

private theorem spinProduct_flipBy (A : Finset (Fin N)) (σ u : Fin N → Bool) :
    spinProduct A (flipBy σ u) = spinProduct A σ * spinProduct A u := by
  simp only [spinProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change IsingModel.spin (xor (σ i) (!u i)) = _
  cases σ i <;> cases u i <;> norm_num [IsingModel.spin]

/-- Core of GKS-II in unnormalized form:
`Z · Σ σ_Bσ_C w − (Σ σ_B w)(Σ σ_C w) ≥ 0` for `w = exp(Σ_k K_k σ_{A_k})`, `K ≥ 0`. -/
private theorem gks_second_core {ι : Type} [Fintype ι] (A : ι → Finset (Fin N)) (K : ι → ℝ)
    (hK : ∀ k, 0 ≤ K k) (B C : Finset (Fin N)) :
    let w : (Fin N → Bool) → ℝ := fun σ => Real.exp (∑ k, K k * spinProduct (A k) σ)
    (∑ σ, spinProduct B σ * w σ) * (∑ σ, spinProduct C σ * w σ) ≤
      (∑ σ, w σ) * (∑ σ, spinProduct B σ * spinProduct C σ * w σ) := by
  intro w
  rw [← sub_nonneg, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun τ σ => _),
    ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  -- Reindex the inner sum by `τ = σ·u`.
  have hInner : ∀ σ, (∑ τ, (w τ * (spinProduct B σ * spinProduct C σ * w σ) -
      spinProduct B σ * w σ * (spinProduct C τ * w τ))) =
      ∑ u, (1 - spinProduct C u) *
        (spinProduct (B ∆ C) σ *
          Real.exp (∑ k, (K k * (1 + spinProduct (A k) u)) * spinProduct (A k) σ)) := by
    intro σ
    refine (Fintype.sum_equiv (flipBy σ) _ _ fun u => ?_).symm
    simp only [w, spinProduct_flipBy, ← spinProduct_mul]
    have hExp : Real.exp (∑ k, (K k * (1 + spinProduct (A k) u)) * spinProduct (A k) σ) =
        Real.exp (∑ k, K k * (spinProduct (A k) σ * spinProduct (A k) u)) *
          Real.exp (∑ k, K k * spinProduct (A k) σ) := by
      rw [← Real.exp_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hExp]
    ring
  simp only [hInner]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun u _ => ?_
  rw [← Finset.mul_sum]
  refine mul_nonneg ?_ (sum_mul_exp_nonneg A _ (fun k => ?_) _)
  · rcases spinProduct_sq C u with h | h <;> rw [h] <;> norm_num
  · rcases spinProduct_sq (A k) u with h | h <;> rw [h] <;> norm_num [hK k]

/-! ## Main results -/

/-- The partition function of the multi-spin model is positive. -/
private theorem gksPartition_pos (J : Finset (Fin N) → ℝ) : 0 < gksPartition J :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- **First Griffiths (GKS-I) inequality.** For ferromagnetic multi-spin couplings
`J_A ≥ 0`, every spin-product correlation is nonnegative: `⟨σ_B⟩ ≥ 0`. -/
theorem gks_first (J : Finset (Fin N) → ℝ) (hJ : ∀ A, 0 ≤ J A) (B : Finset (Fin N)) :
    0 ≤ gksExpect J (spinProduct B) :=
  div_nonneg (sum_mul_exp_nonneg id J hJ B) (gksPartition_pos J).le

/-- **Second Griffiths (GKS-II) inequality.** For ferromagnetic multi-spin couplings
`J_A ≥ 0`, spin products are positively correlated: `⟨σ_B σ_C⟩ ≥ ⟨σ_B⟩⟨σ_C⟩`. -/
theorem gks_second (J : Finset (Fin N) → ℝ) (hJ : ∀ A, 0 ≤ J A) (B C : Finset (Fin N)) :
    gksExpect J (spinProduct B) * gksExpect J (spinProduct C) ≤
      gksExpect J (fun σ => spinProduct B σ * spinProduct C σ) := by
  have hZ := gksPartition_pos J
  have hCore := gks_second_core id J hJ B C
  simp only [id] at hCore
  unfold gksExpect
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  have hZ' : gksPartition J = ∑ σ, Real.exp (∑ A, J A * spinProduct A σ) := rfl
  calc (∑ σ, spinProduct B σ * gksWeight J σ) * (∑ σ, spinProduct C σ * gksWeight J σ) *
        gksPartition J
      ≤ gksPartition J * (∑ σ, spinProduct B σ * spinProduct C σ * gksWeight J σ) *
          gksPartition J := by
        refine mul_le_mul_of_nonneg_right ?_ hZ.le
        rw [hZ']
        exact hCore
    _ = _ := by ring

/-! ## Pair couplings and a field: the finite-graph Ising model of CP-02 -/

section FiniteGraph

variable {n : ℕ} {g : SimpleGraph (Fin n)}

-- Spin products of the CP-02 energy: ordered pairs (bonds) and single sites (field).
private def isingSets : (Fin n × Fin n) ⊕ Fin n → Finset (Fin n)
  | .inl p => {p.1, p.2}
  | .inr i => {i}

open scoped Classical in
-- Their couplings; each bond appears twice among ordered pairs, hence `βJ/2`.
private noncomputable def isingCouplings (model : IsingModel g) (β : ℝ) :
    (Fin n × Fin n) ⊕ Fin n → ℝ
  | .inl p => if g.Adj p.1 p.2 then β * model.J / 2 else 0
  | .inr _ => β * model.h

private theorem isingCouplings_nonneg (model : IsingModel g) {β : ℝ} (hβ : 0 ≤ β)
    (hJ : 0 ≤ model.J) (hh : 0 ≤ model.h) (k : (Fin n × Fin n) ⊕ Fin n) :
    0 ≤ isingCouplings model β k := by
  rcases k with p | i
  · simp only [isingCouplings]
    split_ifs
    · positivity
    · exact le_rfl
  · exact mul_nonneg hβ hh

private theorem neg_beta_energy_eq (model : IsingModel g) (β : ℝ) (σ : Fin n → Bool) :
    -β * model.energy Finset.univ σ =
      ∑ k, isingCouplings model β k * spinProduct (isingSets k) σ := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hPair : ∀ x y : Fin n, isingCouplings model β (.inl (x, y)) *
      spinProduct (isingSets (.inl (x, y))) σ = β * model.J / 2 * model.pairSpin σ x y := by
    intro x y
    simp only [isingCouplings, isingSets, IsingModel.pairSpin]
    split_ifs with hAdj
    · rw [spinProduct, Finset.prod_pair (g.ne_of_adj hAdj)]
    · rw [zero_mul, mul_zero]
  have hSite : ∀ i : Fin n, isingCouplings model β (.inr i) *
      spinProduct (isingSets (.inr i)) σ = β * model.h * IsingModel.spin (σ i) := by
    intro i
    simp only [isingCouplings, isingSets, spinProduct, Finset.prod_singleton]
  simp only [hPair, hSite, ← Finset.mul_sum, IsingModel.energy]
  ring

private theorem isingGibbs_eq (model : IsingModel g) (β : ℝ) (σ : Fin n → Bool) :
    isingGibbs model β σ =
      Real.exp (∑ k, isingCouplings model β k * spinProduct (isingSets k) σ) /
        ∑ τ, Real.exp (∑ k, isingCouplings model β k * spinProduct (isingSets k) τ) := by
  change Real.exp (-β * model.energy Finset.univ σ) /
    ∑ τ, Real.exp (-β * model.energy Finset.univ τ) = _
  simp only [neg_beta_energy_eq]

private theorem isingGibbs_sum_eq (model : IsingModel g) (β : ℝ) (f : (Fin n → Bool) → ℝ) :
    ∑ σ, isingGibbs model β σ * f σ =
      (∑ σ, f σ * Real.exp (∑ k, isingCouplings model β k * spinProduct (isingSets k) σ)) /
        ∑ τ, Real.exp (∑ k, isingCouplings model β k * spinProduct (isingSets k) τ) := by
  simp only [isingGibbs_eq]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- **GKS-I for the CP-02 model.** For a ferromagnetic finite-graph Ising model
(`J ≥ 0`, `h ≥ 0`) at inverse temperature `β ≥ 0`, `⟨σ_B⟩ ≥ 0` for every set `B` of sites. -/
theorem ising_gks_first (model : IsingModel g) (β : ℝ) (hβ : 0 ≤ β) (hJ : 0 ≤ model.J)
    (hh : 0 ≤ model.h) (B : Finset (Fin n)) :
    0 ≤ ∑ σ, isingGibbs model β σ * spinProduct B σ := by
  rw [isingGibbs_sum_eq]
  exact div_nonneg (sum_mul_exp_nonneg _ _ (isingCouplings_nonneg model hβ hJ hh) B)
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- For a ferromagnetic finite-graph Ising model, the magnetization of every site and the
spin-spin correlation of every pair of sites are nonnegative:
`⟨σ_i⟩ ≥ 0` and `⟨σ_i σ_j⟩ ≥ 0`. -/
theorem ising_spin_correlations_nonneg (model : IsingModel g) (β : ℝ) (hβ : 0 ≤ β)
    (hJ : 0 ≤ model.J) (hh : 0 ≤ model.h) (i j : Fin n) :
    0 ≤ ∑ σ, isingGibbs model β σ * IsingModel.spin (σ i) ∧
      0 ≤ ∑ σ, isingGibbs model β σ * (IsingModel.spin (σ i) * IsingModel.spin (σ j)) := by
  constructor
  · simpa [spinProduct] using ising_gks_first model β hβ hJ hh {i}
  · by_cases hij : i = j
    · subst hij
      simp only [spin_mul_self, mul_one]
      exact (isingGibbs_probability model β).2 ▸ zero_le_one
    · simpa [spinProduct, Finset.prod_pair hij] using ising_gks_first model β hβ hJ hh {i, j}

/-- **GKS-II for the CP-02 model.** For a ferromagnetic finite-graph Ising model
(`J ≥ 0`, `h ≥ 0`, `β ≥ 0`), `⟨σ_B σ_C⟩ ≥ ⟨σ_B⟩⟨σ_C⟩` for all sets `B`, `C` of sites. -/
theorem ising_gks_second (model : IsingModel g) (β : ℝ) (hβ : 0 ≤ β) (hJ : 0 ≤ model.J)
    (hh : 0 ≤ model.h) (B C : Finset (Fin n)) :
    (∑ σ, isingGibbs model β σ * spinProduct B σ) *
        (∑ σ, isingGibbs model β σ * spinProduct C σ) ≤
      ∑ σ, isingGibbs model β σ * (spinProduct B σ * spinProduct C σ) := by
  have hCore := gks_second_core isingSets (isingCouplings model β)
    (isingCouplings_nonneg model hβ hJ hh) B C
  simp only at hCore
  rw [isingGibbs_sum_eq, isingGibbs_sum_eq, isingGibbs_sum_eq]
  set w : (Fin n → Bool) → ℝ :=
    fun σ => Real.exp (∑ k, isingCouplings model β k * spinProduct (isingSets k) σ) with hw
  have hZ : 0 < ∑ σ, w σ := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  calc (∑ σ, spinProduct B σ * w σ) * (∑ σ, spinProduct C σ * w σ) * ∑ τ, w τ
      ≤ (∑ τ, w τ) * (∑ σ, spinProduct B σ * spinProduct C σ * w σ) * ∑ τ, w τ :=
        mul_le_mul_of_nonneg_right hCore hZ.le
    _ = _ := by ring

end FiniteGraph

end Coelestis.CriticalPhenomena
