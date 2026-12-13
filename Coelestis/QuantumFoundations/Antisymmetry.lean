import QM.ManyBody.Symmetrizer
import DFT.Lattice.Fermions.SecondQuantization
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# QM-13 · Identical-fermion antisymmetry in a finite orbital basis

For `M` orthonormal spin orbitals and `N` labelled particle slots (including `N = 0`), the
tensor-power coordinates are complex amplitudes on tuples `Fin N → Fin M`. The signed
permutation average `QM.ManyBody.anti` is an orthogonal projection for the coordinate
inner product, by the upstream idempotence and self-adjointness theorems.

Equal orbitals give equal columns in the determinant of the projected product. To count
the dimension, evaluate at the sorted tuple of each `N`-element configuration. Antisymmetry
determines every other coordinate, while projected basis products realize any prescribed
values on the sorted tuples. The fermionic exchange law is used here as the definition of
the sector.
-/

namespace Coelestis.QuantumFoundations

open QM.ManyBody DFT.Lattice.Fermions
open scoped BigOperators

/-- A product of one-particle orbitals vanishes under antisymmetrization if two slots
contain the same orbital. -/
theorem antisymmetrize_product_eq_zero {M N : ℕ} (φ : Fin N → Fin M → ℂ)
    {i j : Fin N} (hij : i ≠ j) (hφ : φ i = φ j) :
    anti (fun x : Fin N → Fin M => ∏ k, φ k (x k)) = 0 := by
  funext x
  rw [anti_prod, Matrix.det_zero_of_column_eq hij (by intro k; simp [hφ]), mul_zero]
  rfl

private theorem antisymmetric_eq_zero_of_collision {M N : ℕ}
    {f : (Fin N → Fin M) → ℂ} (hf : IsAntiFun f) {x : Fin N → Fin M}
    (hx : ¬ Function.Injective x) : f x = 0 := by
  classical
  simp only [Function.Injective, not_forall] at hx
  obtain ⟨i, j, hxi, hij⟩ := hx
  have h := congrFun (hf (Equiv.swap i j)) x
  change f (x ∘ Equiv.swap i j) = ((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : ℂ) * f x at h
  rw [show x ∘ Equiv.swap i j = x from funext (Equiv.apply_swap_eq_self hxi),
    Equiv.Perm.sign_swap hij] at h
  simp at h
  linear_combination h / 2

private theorem sorted_product_value {M N : ℕ} (s t : Conf M N) :
    ((N.factorial : ℂ) • anti (fun x : Fin N → Fin M =>
      ∏ k, if x k = τs s k then (1 : ℂ) else 0)) (τs t) = if s = t then 1 else 0 := by
  classical
  have hfac : (N.factorial : ℂ) ≠ 0 := factorial_ne_zero'
  rw [Pi.smul_apply, anti_prod (fun k x => if x = τs s k then (1 : ℂ) else 0),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
  split_ifs with hst
  · subst t
    rw [show (Matrix.of fun k j : Fin N => if τs s k = τs s j then (1 : ℂ) else 0) = 1 by
      ext k j
      simp [Matrix.one_apply, (τs_injective s).eq_iff]]
    exact Matrix.det_one
  · have h : ∃ k, τs t k ∉ s.1 := by
      by_contra! hall
      apply hst
      apply Subtype.ext
      symm
      apply Finset.eq_of_subset_of_card_le _ (s.2.trans t.2.symm).le
      intro x hx
      obtain ⟨k, rfl⟩ := τs_surj t hx
      exact hall k
    obtain ⟨k, hk⟩ := h
    apply Matrix.det_eq_zero_of_row_eq_zero k
    intro j
    have hne : τs t k ≠ τs s j := fun heq => hk (heq ▸ τs_mem s j)
    simp [hne]

/-- The antisymmetric sector of `N` particles in `M` spin orbitals has dimension
`M.choose N`, including the vacuum and the zero sector for overfilling. -/
theorem finrank_antisymmetrizer_range (M N : ℕ) :
    Module.finrank ℂ (LinearMap.range
      (anti : ((Fin N → Fin M) → ℂ) →ₗ[ℂ] ((Fin N → Fin M) → ℂ))) = M.choose N := by
  classical
  let A : ((Fin N → Fin M) → ℂ) →ₗ[ℂ] ((Fin N → Fin M) → ℂ) := anti
  let eval : A.range →ₗ[ℂ] (Conf M N → ℂ) :=
    { toFun := fun f s => f.1 (τs s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective eval := by
    apply (LinearMap.ker_eq_bot (f := eval)).mp
    rw [LinearMap.ker_eq_bot']
    intro f h
    have hf : IsAntiFun f.1 := (mem_range_anti_iff _).mp f.2
    apply Subtype.ext
    funext x
    change f.1 x = 0
    by_cases hx : Function.Injective x
    · let s : Conf M N := ⟨Finset.univ.image x, by
        rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]⟩
      obtain ⟨σ, hσ⟩ := exists_perm_of_injective s hx
        (fun k => Finset.mem_image_of_mem x (Finset.mem_univ k))
      have hEval : f.1 (τs s) = 0 := congrFun h s
      rw [show x = τs s ∘ σ from funext hσ]
      change permL σ f.1 (τs s) = 0
      rw [hf σ, Pi.smul_apply, hEval, smul_zero]
    · exact antisymmetric_eq_zero_of_collision hf hx
  have hsurj : Function.Surjective eval := by
    intro g
    let preimage : (Fin N → Fin M) → ℂ :=
      ∑ s : Conf M N, (g s * (N.factorial : ℂ)) •
        (fun x => ∏ k, if x k = τs s k then (1 : ℂ) else 0)
    refine ⟨⟨A preimage, LinearMap.mem_range_self A preimage⟩, ?_⟩
    funext t
    change A preimage (τs t) = g t
    simp only [preimage, map_sum, map_smul, Finset.sum_apply, mul_smul]
    simp_rw [show ∀ s : Conf M N, (g s • ((N.factorial : ℂ) •
        A (fun x => ∏ k, if x k = τs s k then (1 : ℂ) else 0))) (τs t) =
        g s * (if s = t then 1 else 0) by
      intro s
      rw [Pi.smul_apply, smul_eq_mul, sorted_product_value]]
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  change Module.finrank ℂ A.range = _
  rw [(LinearEquiv.ofBijective eval ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi]
  let e : Conf M N ≃ ↑((Finset.univ : Finset (Fin M)).powersetCard N) :=
    { toFun := fun s => ⟨s.1, Finset.mem_powersetCard_univ.mpr s.2⟩
      invFun := fun s => ⟨s.1, Finset.mem_powersetCard_univ.mp s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

end Coelestis.QuantumFoundations
