import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Module

/-!
# CB-03 · Full valence bond and full CI coincide in the same basis (proof)

Proofs of the statements in `CoelestisStatements/Bonding/CoulsonFischer.lean`, under the same
names. Catalogue id CB-03.

**Proof sketch.** Each MO configuration is a nonzero multiple of its unnormalized version, and
nonzero scalings do not change a span. With `g = a + b`, `u = a − b`:
`gg = aa + bb + Φ_cov`, `uu = aa + bb − Φ_cov`, `gu + ug = 2(aa − bb)`, and conversely
`aa = (gg + uu)/4 + (gu + ug)/4`, `bb = (gg + uu)/4 − (gu + ug)/4`, `Φ_cov = (gg − uu)/2`;
on the g-symmetric side `gg = Φ_ion + Φ_cov`, `uu = Φ_ion − Φ_cov`. Both inclusions of spans
follow. In the product basis `e i ⊗ e j` the swap exchanges the coefficients `(i, j)` and `(j, i)`,
so a symmetric tensor is `c₀₀ aa + c₁₁ bb + c₀₁ Φ_cov`; reading off the coordinates `(0,0)`,
`(1,1)`, `(0,1)` shows the three VB structures (and `Φ_cov`, `Φ_ion`) are linearly independent,
giving dimensions 3 and 2. The Rayleigh corollaries are rewriting by the span equalities.

**Theory.** For H₂ in a minimal basis of two real atomic orbitals `a`, `b`, the full valence-bond
wavefunction (covalent plus ionic structures) and the full configuration-interaction wavefunction
(the MO configurations `σ_g²`, `σ_u²` and, for the full space, the `σ_gσ_u` singlet) span the same
space of two-electron functions, so they give the same variational energy (Coulson and Fischer
1949). Catalogue id CB-03.

**Setting.** `V` is any real vector space holding the orbitals; the two-electron spatial functions
are `V ⊗[ℝ] V`, with `x ⊗ₜ y` read as `x(1)y(2)`. In the singlet, `S_z = 0` sector the spatial part
is symmetric under exchange of electrons 1 and 2 (`symmetricTensors`); the spin factor is left out.
The structures and configurations, all unnormalized except the MOs:
* VB: `aa`, `bb` (the two ionic structures) and `Φ_cov = ab + ba`; g-symmetric `Φ_ion = aa + bb`.
* MO: `σ_g = (a + b)/√(2(1 + S))`, `σ_u = (a − b)/√(2(1 − S))`; configurations `σ_gσ_g`,
  `σ_uσ_u` and the singlet `σ_gσ_u + σ_uσ_g` (symmetry-broken, u-symmetric).

**Assumptions.** Physically `S` can represent the overlap `⟨a, b⟩` of normalized orbitals.
Here `S` is an independent real parameter: no inner product or equality to an overlap is assumed.
It enters only through the MO scaling factors, and `|S| < 1` keeps both finite and nonzero.
The span identities need nothing else. The dimension statements assume that `a, b` form a basis of
the orbital space (`e : Basis (Fin 2) ℝ V`, `a = e 0`, `b = e 1`), i.e. linear independence. The
variational corollary holds for every pair of bilinear forms `H` (Hamiltonian) and `O` (overlap);
the physical case of symmetric `H` and positive-definite `O` is a special case, so no such
hypothesis is imposed. The common energy is stated as equality of the sets of Rayleigh quotients
and of their infima (`sInf`).

**Not covered here.** Larger basis sets, spin-coupled VB with several non-orthogonal structures
beyond H₂, the Coulson–Fischer optimized non-orthogonal orbitals, the triplet sector, the explicit
spin functions, and the actual energy values or integrals. The general Fock-space statement of
full CI is CR-01 (`Coelestis.Correlation.FullCI`); this entry is self-contained and does not
import it.
-/

namespace Coelestis.Bonding
open TensorProduct Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Covalent (Heitler–London) structure `a(1)b(2) + b(1)a(2)`, unnormalized. -/
def covalent (a b : V) : V ⊗[ℝ] V := a ⊗ₜ b + b ⊗ₜ a
/-- Ionic structure `a(1)a(2) + b(1)b(2)` (the g-combination of `H⁻H⁺` and `H⁺H⁻`),
unnormalized. -/
def ionic (a b : V) : V ⊗[ℝ] V := a ⊗ₜ a + b ⊗ₜ b
/-- Bonding MO `σ_g = (a + b)/√(2(1 + S))`, with scaling parameter `S` (physically the overlap when the corresponding hypotheses hold). -/
noncomputable def sigmaG (S : ℝ) (a b : V) : V := (√(2 * (1 + S)))⁻¹ • (a + b)
/-- Antibonding MO `σ_u = (a − b)/√(2(1 − S))`, with scaling parameter `S` (physically the overlap when the corresponding hypotheses hold). -/
noncomputable def sigmaU (S : ℝ) (a b : V) : V := (√(2 * (1 - S)))⁻¹ • (a - b)
/-- Full valence-bond space: span of the structures `aa`, `bb` and `ab + ba`. -/
def fullVBSpace (a b : V) : Submodule ℝ (V ⊗[ℝ] V) :=
  Submodule.span ℝ {a ⊗ₜ a, b ⊗ₜ b, covalent a b}
/-- Full CI space in the MO basis: span of `σ_gσ_g`, `σ_uσ_u` and `σ_gσ_u + σ_uσ_g`. -/
noncomputable def fullCISpace (S : ℝ) (a b : V) : Submodule ℝ (V ⊗[ℝ] V) :=
  Submodule.span ℝ {sigmaG S a b ⊗ₜ sigmaG S a b, sigmaU S a b ⊗ₜ sigmaU S a b,
    sigmaG S a b ⊗ₜ sigmaU S a b + sigmaU S a b ⊗ₜ sigmaG S a b}
/-- g-symmetric valence-bond space: span of `Φ_cov` and `Φ_ion`. -/
def geradeVBSpace (a b : V) : Submodule ℝ (V ⊗[ℝ] V) :=
  Submodule.span ℝ {covalent a b, ionic a b}
/-- g-symmetric CI space: span of the closed-shell configurations `σ_g²` and `σ_u²`. -/
noncomputable def geradeCISpace (S : ℝ) (a b : V) : Submodule ℝ (V ⊗[ℝ] V) :=
  Submodule.span ℝ {sigmaG S a b ⊗ₜ sigmaG S a b, sigmaU S a b ⊗ₜ sigmaU S a b}
/-- Symmetric two-electron spatial functions: tensors fixed by the swap of electrons 1 and 2. -/
def symmetricTensors (V : Type*) [AddCommGroup V] [Module ℝ V] : Submodule ℝ (V ⊗[ℝ] V) :=
  LinearMap.ker ((TensorProduct.comm ℝ V V).toLinearMap - LinearMap.id)
/-- Rayleigh quotients `H(ψ,ψ)/O(ψ,ψ)` of the nonzero vectors of `W`, for a Hamiltonian form `H`
and an overlap form `O`. -/
def rayleighQuotients (H O : LinearMap.BilinForm ℝ (V ⊗[ℝ] V)) (W : Submodule ℝ (V ⊗[ℝ] V)) :
    Set ℝ :=
  {r | ∃ ψ ∈ W, ψ ≠ 0 ∧ r = H ψ ψ / O ψ ψ}

private theorem span_pair_smul {M : Type*} [AddCommGroup M] [Module ℝ M] {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (x y : M) :
    Submodule.span ℝ {α • x, β • y} = Submodule.span ℝ {x, y} := by
  rw [Submodule.span_insert, Submodule.span_insert,
    Submodule.span_singleton_smul_eq hα.isUnit, Submodule.span_singleton_smul_eq hβ.isUnit]

private theorem span_triple_smul {M : Type*} [AddCommGroup M] [Module ℝ M] {α β γ : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (x y z : M) :
    Submodule.span ℝ {α • x, β • y, γ • z} = Submodule.span ℝ {x, y, z} := by
  rw [Submodule.span_insert, Submodule.span_insert (x := x), span_pair_smul hβ hγ,
    Submodule.span_singleton_smul_eq hα.isUnit]

private theorem mem_span_triple {M : Type*} [AddCommGroup M] [Module ℝ M] {x y z w : M}
    (α β γ : ℝ) (hw : w = α • x + β • y + γ • z) : w ∈ Submodule.span ℝ {x, y, z} := by
  rw [hw]
  refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    <;> simp

private theorem mem_span_pair {M : Type*} [AddCommGroup M] [Module ℝ M] {x y w : M}
    (α β : ℝ) (hw : w = α • x + β • y) : w ∈ Submodule.span ℝ {x, y} := by
  rw [hw]
  refine add_mem ?_ ?_ <;> refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp

private theorem mo_norm_ne_zero {S : ℝ} (hS : |S| < 1) :
    (√(2 * (1 + S)))⁻¹ ≠ 0 ∧ (√(2 * (1 - S)))⁻¹ ≠ 0 := by
  rw [abs_lt] at hS
  constructor <;> exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith))

private theorem gg_eq (S : ℝ) (a b : V) : sigmaG S a b ⊗ₜ sigmaG S a b =
    ((√(2 * (1 + S)))⁻¹ * (√(2 * (1 + S)))⁻¹) • ((a + b) ⊗ₜ[ℝ] (a + b)) := by
  simp only [sigmaG, smul_tmul', tmul_smul, smul_smul]

private theorem uu_eq (S : ℝ) (a b : V) : sigmaU S a b ⊗ₜ sigmaU S a b =
    ((√(2 * (1 - S)))⁻¹ * (√(2 * (1 - S)))⁻¹) • ((a - b) ⊗ₜ[ℝ] (a - b)) := by
  simp only [sigmaU, smul_tmul', tmul_smul, smul_smul]

private theorem gu_eq (S : ℝ) (a b : V) :
    sigmaG S a b ⊗ₜ sigmaU S a b + sigmaU S a b ⊗ₜ sigmaG S a b =
    ((√(2 * (1 + S)))⁻¹ * (√(2 * (1 - S)))⁻¹) •
      ((a + b) ⊗ₜ[ℝ] (a - b) + (a - b) ⊗ₜ[ℝ] (a + b)) := by
  simp only [sigmaG, sigmaU, tmul_add, add_tmul, tmul_sub, sub_tmul, ← smul_tmul', tmul_smul]
  module

/-- **Coulson–Fischer, full space.** In the minimal basis, the full VB space equals the full CI
space built from the normalized MOs. -/
theorem fullVB_eq_fullCI (S : ℝ) (a b : V) (hS : |S| < 1) :
    fullVBSpace a b = fullCISpace S a b := by
  obtain ⟨hg, hu⟩ := mo_norm_ne_zero hS
  rw [fullCISpace, gg_eq, uu_eq, gu_eq,
    span_triple_smul (mul_ne_zero hg hg) (mul_ne_zero hu hu) (mul_ne_zero hg hu), fullVBSpace]
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro w (rfl | rfl | rfl)
  · exact mem_span_triple (1/4) (1/4) (1/4) (by
      simp only [tmul_add, add_tmul, tmul_sub, sub_tmul]; module)
  · exact mem_span_triple (1/4) (1/4) (-1/4) (by
      simp only [tmul_add, add_tmul, tmul_sub, sub_tmul]; module)
  · exact mem_span_triple (1/2) (-1/2) 0 (by
      simp only [covalent, tmul_add, add_tmul, tmul_sub, sub_tmul]; module)
  · exact mem_span_triple 1 1 1 (by
      simp only [covalent, tmul_add, add_tmul]; module)
  · exact mem_span_triple 1 1 (-1) (by
      simp only [covalent, tmul_sub, sub_tmul]; module)
  · exact mem_span_triple 2 (-2) 0 (by
      simp only [covalent, tmul_add, add_tmul, tmul_sub, sub_tmul]; module)

/-- **Coulson–Fischer, g-symmetric space.** `span{Φ_cov, Φ_ion} = span{σ_g², σ_u²}`. -/
theorem geradeVB_eq_geradeCI (S : ℝ) (a b : V) (hS : |S| < 1) :
    geradeVBSpace a b = geradeCISpace S a b := by
  obtain ⟨hg, hu⟩ := mo_norm_ne_zero hS
  rw [geradeCISpace, gg_eq, uu_eq, span_pair_smul (mul_ne_zero hg hg) (mul_ne_zero hu hu),
    geradeVBSpace]
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro w (rfl | rfl)
  · exact mem_span_pair (1/2) (-1/2) (by
      simp only [covalent, tmul_add, add_tmul, tmul_sub, sub_tmul]; module)
  · exact mem_span_pair (1/2) (1/2) (by
      simp only [ionic, tmul_add, add_tmul, tmul_sub, sub_tmul]; module)
  · exact mem_span_pair 1 1 (by
      simp only [covalent, ionic, tmul_add, add_tmul]; module)
  · exact mem_span_pair (-1) 1 (by
      simp only [covalent, ionic, tmul_sub, sub_tmul]; module)

private theorem repr_comm (e : Basis (Fin 2) ℝ V) (ψ : V ⊗[ℝ] V) (i j : Fin 2) :
    (e.tensorProduct e).repr (TensorProduct.comm ℝ V V ψ) (i, j) =
      (e.tensorProduct e).repr ψ (j, i) := by
  induction ψ using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- When `a, b` form a basis of the orbital space, the full VB space is the whole space of
symmetric (singlet spatial) two-electron functions. -/
theorem fullVBSpace_eq_symmetricTensors (e : Basis (Fin 2) ℝ V) :
    fullVBSpace (e 0) (e 1) = symmetricTensors V := by
  apply le_antisymm
  · rw [fullVBSpace, Submodule.span_le]
    rintro w (rfl | rfl | rfl) <;>
      simp [symmetricTensors, covalent, add_comm]
  · intro ψ hψ
    have hsym : TensorProduct.comm ℝ V V ψ = ψ := by
      simpa [symmetricTensors, sub_eq_zero] using hψ
    have h01 : (e.tensorProduct e).repr ψ (0, 1) = (e.tensorProduct e).repr ψ (1, 0) := by
      rw [← repr_comm, hsym]
    refine mem_span_triple ((e.tensorProduct e).repr ψ (0, 0))
      ((e.tensorProduct e).repr ψ (1, 1)) ((e.tensorProduct e).repr ψ (0, 1)) ?_
    conv_lhs => rw [← (e.tensorProduct e).sum_repr ψ]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Basis.tensorProduct_apply, covalent, smul_add]
    rw [h01]; abel

private theorem linearIndependent_VB (e : Basis (Fin 2) ℝ V) :
    LinearIndependent ℝ ![e 0 ⊗ₜ[ℝ] e 0, e 1 ⊗ₜ e 1, covalent (e 0) (e 1)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h := fun p => congrArg (fun ψ => (e.tensorProduct e).repr ψ p) hg
  have h00 := h (0, 0); have h11 := h (1, 1); have h01 := h (0, 1)
  simp [Fin.sum_univ_three, covalent] at h00 h11 h01
  intro i; fin_cases i <;> simp [h00, h11, h01]

/-- The full singlet space has dimension 3. -/
theorem finrank_fullVBSpace (e : Basis (Fin 2) ℝ V) :
    finrank ℝ (fullVBSpace (e 0) (e 1)) = 3 := by
  have hr : Set.range ![e 0 ⊗ₜ[ℝ] e 0, e 1 ⊗ₜ e 1, covalent (e 0) (e 1)] =
      {e 0 ⊗ₜ[ℝ] e 0, e 1 ⊗ₜ e 1, covalent (e 0) (e 1)} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.singleton_union, Set.singleton_union]
  rw [fullVBSpace, ← hr, finrank_span_eq_card (linearIndependent_VB e), Fintype.card_fin]

private theorem linearIndependent_gerade (e : Basis (Fin 2) ℝ V) :
    LinearIndependent ℝ ![covalent (e 0) (e 1), ionic (e 0) (e 1)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h := fun p => congrArg (fun ψ => (e.tensorProduct e).repr ψ p) hg
  have h00 := h (0, 0); have h01 := h (0, 1)
  simp [Fin.sum_univ_two, covalent, ionic] at h00 h01
  intro i; fin_cases i <;> simp [h00, h01]

/-- The g-symmetric space has dimension 2. -/
theorem finrank_geradeVBSpace (e : Basis (Fin 2) ℝ V) :
    finrank ℝ (geradeVBSpace (e 0) (e 1)) = 2 := by
  have hr : Set.range ![covalent (e 0) (e 1), ionic (e 0) (e 1)] =
      {covalent (e 0) (e 1), ionic (e 0) (e 1)} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [geradeVBSpace, ← hr, finrank_span_eq_card (linearIndependent_gerade e), Fintype.card_fin]

/-- **Variational corollary, full space.** For every Hamiltonian form `H` and overlap form `O`,
full VB and full CI have the same Rayleigh quotients, hence the same infimum (variational
energy). -/
theorem fullVB_rayleigh_eq_fullCI (H O : LinearMap.BilinForm ℝ (V ⊗[ℝ] V)) (S : ℝ) (a b : V)
    (hS : |S| < 1) :
    rayleighQuotients H O (fullVBSpace a b) = rayleighQuotients H O (fullCISpace S a b) ∧
      sInf (rayleighQuotients H O (fullVBSpace a b)) =
        sInf (rayleighQuotients H O (fullCISpace S a b)) := by
  rw [fullVB_eq_fullCI S a b hS]; exact ⟨rfl, rfl⟩

/-- **Variational corollary, g-symmetric space.** Two-structure VB and two-configuration CI
have the same Rayleigh quotients and the same infimum. -/
theorem geradeVB_rayleigh_eq_geradeCI (H O : LinearMap.BilinForm ℝ (V ⊗[ℝ] V)) (S : ℝ)
    (a b : V) (hS : |S| < 1) :
    rayleighQuotients H O (geradeVBSpace a b) = rayleighQuotients H O (geradeCISpace S a b) ∧
      sInf (rayleighQuotients H O (geradeVBSpace a b)) =
        sInf (rayleighQuotients H O (geradeCISpace S a b)) := by
  rw [geradeVB_eq_geradeCI S a b hS]; exact ⟨rfl, rfl⟩

end Coelestis.Bonding
