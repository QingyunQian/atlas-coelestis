import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination


/-!
# RQ-02 · Free Dirac Hamiltonian in momentum space: spectrum `±√(p²c² + m²c⁴)` (proof)

Proofs of the statements in `CoelestisStatements/Relativistic/DiracSpectrum.lean`, under the same
names. Catalogue id RQ-02.

**Theory.** The free Dirac Hamiltonian in momentum space, `H(p) = c Σᵢ αᵢ pᵢ + β m c²`, squares
to `E_p² · 1` with `E_p = √(c²|p|² + m²c⁴)`, because the Dirac matrices satisfy the Clifford
relations `{αᵢ, αⱼ} = 2 δᵢⱼ`, `{αᵢ, β} = 0`, `β² = 1`. Hence its eigenvalues are `±E_p`; when
`E_p > 0` both signs occur, each with a two-dimensional eigenspace (the two spin states).

**Setting.** Finite-dimensional: for one fixed momentum `p ∈ ℝ³` (`EuclideanSpace ℝ (Fin 3)`,
so `|p|` is the Euclidean norm), `H(p)` is a `4 × 4` complex matrix acting on `Fin 4 → ℂ`. The
matrices are written out explicitly in the Dirac (standard) representation,
`αᵢ = [[0, σᵢ], [σᵢ, 0]]` and `β = diag(1, 1, −1, −1)`, with the Pauli matrices
`σ₁ = [[0, 1], [1, 0]]`, `σ₂ = [[0, −i], [i, 0]]`, `σ₃ = [[1, 0], [0, −1]]`. The mass `m` and
the speed of light `c` are arbitrary reals; no sign is assumed. Eigenvalues are those of the
linear map `Matrix.toLin' H(p)` over `ℂ`. The only hypothesis is `E_p > 0` for the statements
that both signs occur with multiplicity two; it fails only when `c = 0`, or when `m = 0` and
`p = 0`, where `H(p) = 0`.

The physlib gamma matrices of RQ-01 are in the chiral representation. The tests check that
`γ⁰` and `γ⁰γⁱ` built from them satisfy the same relations and are conjugate to `β` and `αᵢ`
here by an explicit invertible matrix.

**Not covered here.** The interpretation of the negative-energy states (Dirac sea, hole
theory), the Foldy–Wouthuysen transformation (RQ-04), interactions with external fields, the
position-space Dirac operator, and spinor normalization conventions.

**Proof sketch.** The Clifford relations and `H(p)² = E_p² · 1` are checked entry by entry on the
explicit matrices. If `H v = μ v` with `v ≠ 0`, then `μ² v = H² v = E_p² v`, so `μ = ±E_p`. For
`s = ±E_p ≠ 0`, `H (H + s) = s (H + s)`, so every column of `H + s` lies in the eigenspace for
`s`; two of them (columns `0, 1`, or `2, 3` when `m c² + s = 0`) are independent, so each
eigenspace has dimension at least two. The two eigenspaces meet only in `0`, and `ℂ⁴` has
dimension four, so each has dimension exactly two.
-/

namespace Coelestis.Relativistic

open Matrix Complex Module Module.End

/-- The Dirac matrices `αᵢ = [[0, σᵢ], [σᵢ, 0]]` in the Dirac (standard) representation, built
from the Pauli matrices `σ₁, σ₂, σ₃`; index `0, 1, 2` stands for `x, y, z`. -/
def diracAlpha : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
    !![0, 0, 0, -I; 0, 0, I, 0; 0, -I, 0, 0; I, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]]

/-- The Dirac matrix `β = diag(1, 1, −1, −1)` in the Dirac (standard) representation. -/
def diracBeta : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- The free Dirac Hamiltonian in momentum space, `H(p) = c Σᵢ αᵢ pᵢ + β m c²`, a `4 × 4` complex
matrix for momentum `p ∈ ℝ³`, mass `m` and speed of light `c`. -/
noncomputable def diracHamiltonian (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ i, ((c * p i : ℝ) : ℂ) • diracAlpha i + ((m * c ^ 2 : ℝ) : ℂ) • diracBeta

/-- The relativistic energy `E_p = √(c²|p|² + m²c⁴)`. -/
noncomputable def diracEnergy (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (c ^ 2 * ‖p‖ ^ 2 + m ^ 2 * c ^ 4)

/-- Entrywise evaluation of a product of explicit `4 × 4` matrices. -/
local macro "matrix_entries" : tactic =>
  `(tactic| (ext a b; fin_cases a <;> fin_cases b <;>
    simp [diracAlpha, diracBeta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply,
      Complex.I_mul_I]))

private theorem diracAlpha_mul_self (i : Fin 3) : diracAlpha i * diracAlpha i = 1 := by
  fin_cases i
  · matrix_entries
  · matrix_entries
  · matrix_entries

private theorem diracAlpha_anticomm_01 :
    diracAlpha 0 * diracAlpha 1 + diracAlpha 1 * diracAlpha 0 = 0 := by matrix_entries

private theorem diracAlpha_anticomm_02 :
    diracAlpha 0 * diracAlpha 2 + diracAlpha 2 * diracAlpha 0 = 0 := by matrix_entries

private theorem diracAlpha_anticomm_12 :
    diracAlpha 1 * diracAlpha 2 + diracAlpha 2 * diracAlpha 1 = 0 := by matrix_entries

/-- **Clifford relations for `α`.** `{αᵢ, αⱼ} = 2 δᵢⱼ 1`. -/
theorem diracAlpha_anticomm (i j : Fin 3) :
    diracAlpha i * diracAlpha j + diracAlpha j * diracAlpha i =
      (if i = j then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, diracAlpha_mul_self, two_smul]
  · simp only [hij, ↓reduceIte, zero_smul]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact diracAlpha_anticomm_01
    · exact diracAlpha_anticomm_02
    · rw [add_comm]; exact diracAlpha_anticomm_01
    · exact (hij rfl).elim
    · exact diracAlpha_anticomm_12
    · rw [add_comm]; exact diracAlpha_anticomm_02
    · rw [add_comm]; exact diracAlpha_anticomm_12
    · exact (hij rfl).elim

/-- **Clifford relations, mixed.** `{αᵢ, β} = 0`. -/
theorem diracAlpha_diracBeta_anticomm (i : Fin 3) :
    diracAlpha i * diracBeta + diracBeta * diracAlpha i = 0 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [diracAlpha, diracBeta]

/-- **Clifford relations for `β`.** `β² = 1`. -/
theorem diracBeta_mul_self : diracBeta * diracBeta = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [diracBeta, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit entries of the Hamiltonian. -/
private theorem diracHamiltonian_eq (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    diracHamiltonian c m p =
      let a : ℂ := ((m * c ^ 2 : ℝ) : ℂ)
      let x : ℂ := ((c * p 0 : ℝ) : ℂ)
      let y : ℂ := ((c * p 1 : ℝ) : ℂ)
      let z : ℂ := ((c * p 2 : ℝ) : ℂ)
      !![a, 0, z, x - I * y; 0, a, x + I * y, -z; z, x - I * y, -a, 0; x + I * y, -z, 0, -a] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [diracHamiltonian, diracAlpha, diracBeta, Fin.sum_univ_three] <;> ring

private theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

/-- **Dispersion relation.** `H(p)² = (c²|p|² + m²c⁴) 1`. -/
theorem diracHamiltonian_mul_self (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    diracHamiltonian c m p * diracHamiltonian c m p =
      ((c ^ 2 * ‖p‖ ^ 2 + m ^ 2 * c ^ 4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [diracHamiltonian_eq, norm_sq_eq]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq]

/-- The free Dirac Hamiltonian is Hermitian. -/
theorem diracHamiltonian_isHermitian (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (diracHamiltonian c m p).IsHermitian := by
  rw [diracHamiltonian_eq]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.conjTranspose_apply, Complex.conj_ofReal] <;> ring

/-- The free Dirac Hamiltonian is traceless, so its `±E_p` eigenvalues come in equal numbers. -/
theorem trace_diracHamiltonian (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (diracHamiltonian c m p).trace = 0 := by
  rw [diracHamiltonian_eq]
  simp [Matrix.trace, Fin.sum_univ_four]

private theorem diracEnergy_sq (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    diracEnergy c m p ^ 2 = c ^ 2 * ‖p‖ ^ 2 + m ^ 2 * c ^ 4 :=
  Real.sq_sqrt (by positivity)

private theorem diracHamiltonian_mul_self' (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    diracHamiltonian c m p * diracHamiltonian c m p =
      ((diracEnergy c m p : ℂ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [diracHamiltonian_mul_self, ← Complex.ofReal_pow, diracEnergy_sq]

/-- **Spectrum.** Every eigenvalue of `H(p)` is `E_p` or `−E_p`. -/
theorem eq_diracEnergy_or_neg_of_hasEigenvalue (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (μ : ℂ)
    (hμ : HasEigenvalue (Matrix.toLin' (diracHamiltonian c m p)) μ) :
    μ = (diracEnergy c m p : ℂ) ∨ μ = -(diracEnergy c m p : ℂ) := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hHv : diracHamiltonian c m p *ᵥ v = μ • v := by
    simpa [Matrix.toLin'_apply'] using mem_eigenspace_iff.mp hv.1
  have hsq : ((diracEnergy c m p : ℂ) ^ 2) • v = (μ ^ 2) • v := by
    calc ((diracEnergy c m p : ℂ) ^ 2) • v
        = (diracHamiltonian c m p * diracHamiltonian c m p) *ᵥ v := by
          rw [diracHamiltonian_mul_self', Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (μ ^ 2) • v := by
          rw [← Matrix.mulVec_mulVec, hHv, Matrix.mulVec_smul, hHv, smul_smul, sq]
  have hμsq : μ ^ 2 = (diracEnergy c m p : ℂ) ^ 2 := by
    have h0 : ((diracEnergy c m p : ℂ) ^ 2 - μ ^ 2) • v = 0 := by rw [sub_smul, hsq, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hv.2
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hμsq

/-- Columns of `H + s • 1` lie in the eigenspace of `H` for `s`, when `H² = s² • 1`. -/
private theorem two_le_finrank_eigenspace (H : Matrix (Fin 4) (Fin 4) ℂ) (s : ℂ)
    (hsq : H * H = (s ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) (a b : Fin 4) (hne : a ≠ b)
    (haa : H a a + s ≠ 0) (hbb : H b b + s ≠ 0) (hab : H a b = 0) (hba : H b a = 0) :
    2 ≤ finrank ℂ (eigenspace (Matrix.toLin' H) s) := by
  set M := H + s • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hmem : ∀ w, M *ᵥ w ∈ eigenspace (Matrix.toLin' H) s := by
    intro w
    rw [mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have : H * M = s • M := by
      simp only [M, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hsq, smul_add, smul_smul, sq]
      abel
    rw [this, Matrix.smul_mulVec]
  set x := M *ᵥ Pi.single a 1
  set y := M *ᵥ Pi.single b 1
  have hx : ∀ k, x k = M k a := fun k => by simp [x]
  have hy : ∀ k, y k = M k b := fun k => by simp [y]
  have hMaa : M a a = H a a + s := by simp [M]
  have hMbb : M b b = H b b + s := by simp [M]
  have hMab : M a b = 0 := by simp [M, Matrix.one_apply_ne hne, hab]
  have hMba : M b a = 0 := by simp [M, Matrix.one_apply_ne hne.symm, hba]
  have hli : LinearIndependent ℂ ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro u t hut
    have ha := congrFun hut a
    have hb := congrFun hut b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy, hMaa, hMab, hMba, hMbb,
      Pi.zero_apply, mul_zero, add_zero, zero_add] at ha hb
    exact ⟨(mul_eq_zero.mp ha).resolve_right haa, (mul_eq_zero.mp hb).resolve_right hbb⟩
  have hspan : Submodule.span ℂ (Set.range ![x, y]) ≤ eigenspace (Matrix.toLin' H) s := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact hmem _
    · exact hmem _
  calc 2 = finrank ℂ (Submodule.span ℂ (Set.range ![x, y])) := by
        rw [finrank_span_eq_card hli]; simp
    _ ≤ _ := Submodule.finrank_mono hspan

/-- Eigenspaces for `E` and `-E` together have dimension at most four. -/
private theorem finrank_add_le (H : Matrix (Fin 4) (Fin 4) ℂ) (E : ℂ) (hE : E ≠ 0) :
    finrank ℂ (eigenspace (Matrix.toLin' H) E) + finrank ℂ (eigenspace (Matrix.toLin' H) (-E))
      ≤ 4 := by
  have hinf : eigenspace (Matrix.toLin' H) E ⊓ eigenspace (Matrix.toLin' H) (-E) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, mem_eigenspace_iff, mem_eigenspace_iff] at hv
    have h2 : (2 * E) • v = 0 := by
      have hsplit : (2 * E) • v = E • v - (-E) • v := by
        rw [two_mul, add_smul, neg_smul, sub_neg_eq_add]
      rw [hsplit, ← hv.1, ← hv.2, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hE)
    · simp [h]
  have := Submodule.finrank_sup_add_finrank_inf_eq (eigenspace (Matrix.toLin' H) E)
    (eigenspace (Matrix.toLin' H) (-E))
  rw [hinf, finrank_bot] at this
  have hle :=
    Submodule.finrank_le (eigenspace (Matrix.toLin' H) E ⊔ eigenspace (Matrix.toLin' H) (-E))
  rw [Module.finrank_fin_fun] at hle
  omega

private theorem diracHamiltonian_diag (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    diracHamiltonian c m p 0 0 = ((m * c ^ 2 : ℝ) : ℂ) ∧
    diracHamiltonian c m p 1 1 = ((m * c ^ 2 : ℝ) : ℂ) ∧
    diracHamiltonian c m p 2 2 = -((m * c ^ 2 : ℝ) : ℂ) ∧
    diracHamiltonian c m p 3 3 = -((m * c ^ 2 : ℝ) : ℂ) ∧
    diracHamiltonian c m p 0 1 = 0 ∧ diracHamiltonian c m p 1 0 = 0 ∧
    diracHamiltonian c m p 2 3 = 0 ∧ diracHamiltonian c m p 3 2 = 0 := by
  rw [diracHamiltonian_eq]; simp

/-- Each square root `s` of `E²`, with `E > 0`, has an eigenspace of dimension at least two. -/
private theorem two_le_finrank_eigenspace_dirac (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (s : ℂ) (hs0 : s ≠ 0) (hs : s ^ 2 = (diracEnergy c m p : ℂ) ^ 2) :
    2 ≤ finrank ℂ (eigenspace (Matrix.toLin' (diracHamiltonian c m p)) s) := by
  obtain ⟨h00, h11, h22, h33, h01, h10, h23, h32⟩ := diracHamiltonian_diag c m p
  have hsq : diracHamiltonian c m p * diracHamiltonian c m p =
      (s ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [diracHamiltonian_mul_self', hs]
  by_cases hpos : ((m * c ^ 2 : ℝ) : ℂ) + s = 0
  · refine two_le_finrank_eigenspace _ s hsq 2 3 (by decide) ?_ ?_ h23 h32
    · rw [h22]; intro h; apply hs0; linear_combination (h + hpos) / 2
    · rw [h33]; intro h; apply hs0; linear_combination (h + hpos) / 2
  · refine two_le_finrank_eigenspace _ s hsq 0 1 (by decide) ?_ ?_ h01 h10
    · rwa [h00]
    · rwa [h11]

/-- Both eigenvalue signs, each with a two-dimensional eigenspace. -/
private theorem finrank_eigenspace_pm (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hE : 0 < diracEnergy c m p) :
    finrank ℂ (eigenspace (Matrix.toLin' (diracHamiltonian c m p)) (diracEnergy c m p : ℂ)) = 2 ∧
    finrank ℂ (eigenspace (Matrix.toLin' (diracHamiltonian c m p)) (-(diracEnergy c m p : ℂ))) =
      2 := by
  have hE0 : (diracEnergy c m p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE.ne'
  have hsum := finrank_add_le (diracHamiltonian c m p) _ hE0
  have h1 := two_le_finrank_eigenspace_dirac c m p _ hE0 rfl
  have h2 := two_le_finrank_eigenspace_dirac c m p _ (neg_ne_zero.mpr hE0) (neg_sq _)
  omega

/-- **Positive-energy eigenspace.** When `E_p > 0`, the eigenspace for `E_p` has dimension `2`. -/
theorem finrank_eigenspace_diracEnergy (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hE : 0 < diracEnergy c m p) :
    finrank ℂ (eigenspace (Matrix.toLin' (diracHamiltonian c m p)) (diracEnergy c m p : ℂ)) =
      2 :=
  (finrank_eigenspace_pm c m p hE).1

/-- **Negative-energy eigenspace.** When `E_p > 0`, the eigenspace for `−E_p` has dimension `2`. -/
theorem finrank_eigenspace_neg_diracEnergy (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hE : 0 < diracEnergy c m p) :
    finrank ℂ (eigenspace (Matrix.toLin' (diracHamiltonian c m p)) (-(diracEnergy c m p : ℂ))) =
      2 :=
  (finrank_eigenspace_pm c m p hE).2

/-- **Spectrum, both signs.** When `E_p > 0`, the eigenvalues of `H(p)` are exactly `±E_p`. -/
theorem hasEigenvalue_diracHamiltonian_iff (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (hE : 0 < diracEnergy c m p) (μ : ℂ) :
    HasEigenvalue (Matrix.toLin' (diracHamiltonian c m p)) μ ↔
      μ = (diracEnergy c m p : ℂ) ∨ μ = -(diracEnergy c m p : ℂ) := by
  refine ⟨eq_diracEnergy_or_neg_of_hasEigenvalue c m p μ, ?_⟩
  rintro (rfl | rfl) <;> rw [hasEigenvalue_iff] <;> intro hbot
  · have := finrank_eigenspace_diracEnergy c m p hE
    rw [hbot, finrank_bot] at this; omega
  · have := finrank_eigenspace_neg_diracEnergy c m p hE
    rw [hbot, finrank_bot] at this; omega

end Coelestis.Relativistic
