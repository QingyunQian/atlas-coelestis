import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import OMAIElasticity

/-!
# EA-09 · Born stability criteria for a cubic crystal (proof)

Proofs of the statements in `CoelestisStatements/Elasticity/BornStability.lean`, under the
same names. Catalogue id EA-09.

**Proof sketch.** In Voigt notation the quadratic form of the cubic stiffness matrix is
`εᵀCε = (C11 + 2 C12)/3 · (ε₁ + ε₂ + ε₃)² + (C11 − C12)/3 · Σ_{i<j≤3} (εᵢ − εⱼ)²
+ C44 (ε₄² + ε₅² + ε₆²)`, a sum of three nonnegative pieces when the Born conditions hold,
vanishing only at `ε = 0`. Conversely the strains `(1,1,1,0,0,0)`, `(1,−1,0,0,0,0)` and
`(0,0,0,1,0,0)` have energies `3 (C11 + 2 C12)/2`, `C11 − C12` and `C44/2`. The characteristic
polynomial factors through the block decomposition `C = diag(A, C44 · 1)` (`charpoly_reindex`,
`charpoly_fromBlocks_zero₁₂`) and the `3 × 3` determinant of `X − A`.
-/

namespace Coelestis.Elasticity

open Matrix Polynomial

/-- The upper-left `3 × 3` block of the cubic Voigt stiffness matrix (normal stresses against
normal strains): `C11` on the diagonal and `C12` off it. -/
def cubicNormalBlock (c11 c12 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c11, c12, c12;
     c12, c11, c12;
     c12, c12, c11]

/-- The `6 × 6` Voigt stiffness matrix of a cubic crystal with the cube axes along the
Cartesian axes. Voigt order `1 = xx, 2 = yy, 3 = zz, 4 = yz, 5 = xz, 6 = xy` (indices `0 … 5`
in Lean): `C11` on diagonal entries 1–3, `C12` off the diagonal in the upper-left `3 × 3` block,
`C44` on diagonal entries 4–6, zero elsewhere. -/
def cubicVoigt (c11 c12 c44 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![c11, c12, c12, 0, 0, 0;
     c12, c11, c12, 0, 0, 0;
     c12, c12, c11, 0, 0, 0;
     0, 0, 0, c44, 0, 0;
     0, 0, 0, 0, c44, 0;
     0, 0, 0, 0, 0, c44]

/-- Elastic energy density `½ εᵀ C ε` of a Voigt strain vector `ε`
(`ε₄, ε₅, ε₆` are the engineering shear strains `2 e_yz, 2 e_xz, 2 e_xy`). -/
noncomputable def voigtEnergy (C : Matrix (Fin 6) (Fin 6) ℝ) (ε : Fin 6 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ε ⬝ᵥ (C *ᵥ ε))

/-- The Voigt strain vector `(e_xx, e_yy, e_zz, 2 e_yz, 2 e_xz, 2 e_xy)` of a strain tensor. -/
def voigtStrain (e : OMAI.PhyslibBridge.Elasticity.Tensor2) : Fin 6 → ℝ :=
  ![e 0 0, e 1 1, e 2 2, 2 * e 1 2, 2 * e 0 2, 2 * e 0 1]

private theorem quad_eq (c11 c12 c44 : ℝ) (x : Fin 6 → ℝ) :
    x ⬝ᵥ (cubicVoigt c11 c12 c44 *ᵥ x) =
      c11 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 2 * c12 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)
        + c44 * (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2) := by
  simp [dotProduct, mulVec, Fin.sum_univ_succ, cubicVoigt]
  ring

private theorem real_pos {c11 c12 c44 a b c d e f : ℝ} (hd : 0 < c11 - c12)
    (hb : 0 < c11 + 2 * c12) (h44 : 0 < c44)
    (hle : c11 * (a ^ 2 + b ^ 2 + c ^ 2) + 2 * c12 * (a * b + a * c + b * c)
      + c44 * (d ^ 2 + e ^ 2 + f ^ 2) ≤ 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hid : c11 * (a ^ 2 + b ^ 2 + c ^ 2) + 2 * c12 * (a * b + a * c + b * c)
      + c44 * (d ^ 2 + e ^ 2 + f ^ 2) =
      (c11 + 2 * c12) / 3 * (a + b + c) ^ 2
        + (c11 - c12) / 3 * ((a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2)
        + c44 * (d ^ 2 + e ^ 2 + f ^ 2) := by ring
  rw [hid] at hle
  have p1 := sq_nonneg (a + b + c)
  have p2 := sq_nonneg (a - b)
  have p3 := sq_nonneg (b - c)
  have p4 := sq_nonneg (a - c)
  have p5 := sq_nonneg d
  have p6 := sq_nonneg e
  have p7 := sq_nonneg f
  have t1 : 0 ≤ (c11 + 2 * c12) / 3 * (a + b + c) ^ 2 := by positivity
  have t2 : 0 ≤ (c11 - c12) / 3 * ((a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2) := by positivity
  have t3 : 0 ≤ c44 * (d ^ 2 + e ^ 2 + f ^ 2) := by positivity
  have z1 : (a + b + c) ^ 2 = 0 := by
    rcases mul_eq_zero.mp (show (c11 + 2 * c12) / 3 * (a + b + c) ^ 2 = 0 by linarith) with h | h
    · linarith
    · exact h
  have z2 : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 = 0 := by
    rcases mul_eq_zero.mp (show (c11 - c12) / 3 * ((a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2) = 0
      by linarith) with h | h
    · linarith
    · exact h
  have z3 : d ^ 2 + e ^ 2 + f ^ 2 = 0 := by
    rcases mul_eq_zero.mp (show c44 * (d ^ 2 + e ^ 2 + f ^ 2) = 0 by linarith) with h | h
    · linarith
    · exact h
  have sq0 : ∀ y : ℝ, y ^ 2 ≤ 0 → y = 0 := fun y hy =>
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hy (sq_nonneg y))
  have es := sq0 _ (le_of_eq z1)
  have e1 := sq0 (a - b) (by linarith)
  have e2 := sq0 (b - c) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, sq0 d (by linarith), sq0 e (by linarith),
    sq0 f (by linarith)⟩

private theorem quad_pos {c11 c12 c44 : ℝ} (h : 0 < c11 - c12 ∧ 0 < c11 + 2 * c12 ∧ 0 < c44)
    {x : Fin 6 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (cubicVoigt c11 c12 c44 *ᵥ x) := by
  obtain ⟨hd, hb, h44⟩ := h
  rw [quad_eq]
  by_contra hle
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := real_pos hd hb h44 (not_lt.mp hle)
  apply hx
  funext i
  fin_cases i <;> simpa

private theorem born_of_quad {c11 c12 c44 : ℝ}
    (h : ∀ x : Fin 6 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (cubicVoigt c11 c12 c44 *ᵥ x)) :
    0 < c11 - c12 ∧ 0 < c11 + 2 * c12 ∧ 0 < c44 := by
  have hb := h ![1, 1, 1, 0, 0, 0] (fun h => by simpa using congrFun h 0)
  have hd := h ![1, -1, 0, 0, 0, 0] (fun h => by simpa using congrFun h 0)
  have hs := h ![0, 0, 0, 1, 0, 0] (fun h => by simpa using congrFun h 3)
  rw [quad_eq] at hb hd hs
  simp at hb hd hs
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Block structure.** The cubic Voigt matrix is, after relabelling `Fin 6 ≃ Fin 3 ⊕ Fin 3`,
the block-diagonal matrix `diag(A, C44 · 1₃)` with `A` the normal block. -/
theorem cubicVoigt_eq_reindex_fromBlocks (c11 c12 c44 : ℝ) :
    cubicVoigt c11 c12 c44 =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (cubicNormalBlock c11 c12) 0 0 (c44 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | simp [cubicVoigt, finSumFinEquiv, Fin.addCases, Fin.subNat]

/-- The cubic Voigt matrix is symmetric. -/
theorem cubicVoigt_isHermitian (c11 c12 c44 : ℝ) : (cubicVoigt c11 c12 c44).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **Born stability criteria (matrix form).** The cubic Voigt stiffness matrix is positive
definite iff `C11 − C12 > 0`, `C11 + 2 C12 > 0` and `C44 > 0`. -/
theorem cubicVoigt_posDef_iff (c11 c12 c44 : ℝ) :
    (cubicVoigt c11 c12 c44).PosDef ↔ 0 < c11 - c12 ∧ 0 < c11 + 2 * c12 ∧ 0 < c44 := by
  rw [posDef_iff_dotProduct_mulVec]
  simp only [star_trivial]
  constructor
  · rintro ⟨-, h⟩
    exact born_of_quad fun x hx => h hx
  · intro h
    exact ⟨cubicVoigt_isHermitian c11 c12 c44, fun x hx => quad_pos h hx⟩

/-- **Born stability criteria (energy form).** The elastic energy `½ εᵀ C ε` of a cubic crystal
is positive for every nonzero Voigt strain iff `C11 − C12 > 0`, `C11 + 2 C12 > 0`, `C44 > 0`. -/
theorem cubicVoigt_energy_pos_iff (c11 c12 c44 : ℝ) :
    (∀ ε : Fin 6 → ℝ, ε ≠ 0 → 0 < voigtEnergy (cubicVoigt c11 c12 c44) ε) ↔
      0 < c11 - c12 ∧ 0 < c11 + 2 * c12 ∧ 0 < c44 := by
  constructor
  · intro h
    exact born_of_quad fun x hx => by
      have := h x hx
      unfold voigtEnergy at this
      linarith
  · intro h ε hε
    have := quad_pos h hε
    unfold voigtEnergy
    linarith

/-- **Bulk mode.** The uniform dilation `(1,1,1,0,0,0)` is an eigenvector with eigenvalue
`C11 + 2 C12`. -/
theorem cubicVoigt_mulVec_bulk (c11 c12 c44 : ℝ) :
    cubicVoigt c11 c12 c44 *ᵥ ![1, 1, 1, 0, 0, 0] = (c11 + 2 * c12) • ![1, 1, 1, 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, cubicVoigt] <;> ring

/-- **Tetragonal shear modes.** `(1,−1,0,0,0,0)` and `(1,0,−1,0,0,0)` are eigenvectors with
eigenvalue `C11 − C12`. -/
theorem cubicVoigt_mulVec_tetragonal (c11 c12 c44 : ℝ) :
    cubicVoigt c11 c12 c44 *ᵥ ![1, -1, 0, 0, 0, 0] = (c11 - c12) • ![1, -1, 0, 0, 0, 0] ∧
      cubicVoigt c11 c12 c44 *ᵥ ![1, 0, -1, 0, 0, 0] = (c11 - c12) • ![1, 0, -1, 0, 0, 0] := by
  constructor <;>
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, cubicVoigt] <;> ring

/-- **Shear modes.** The three pure shear strains are eigenvectors with eigenvalue `C44`. -/
theorem cubicVoigt_mulVec_shear (c11 c12 c44 : ℝ) :
    cubicVoigt c11 c12 c44 *ᵥ ![0, 0, 0, 1, 0, 0] = c44 • ![0, 0, 0, 1, 0, 0] ∧
      cubicVoigt c11 c12 c44 *ᵥ ![0, 0, 0, 0, 1, 0] = c44 • ![0, 0, 0, 0, 1, 0] ∧
      cubicVoigt c11 c12 c44 *ᵥ ![0, 0, 0, 0, 0, 1] = c44 • ![0, 0, 0, 0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, cubicVoigt]

/-- **Spectrum with multiplicities.** The characteristic polynomial of the cubic Voigt matrix is
`(X − (C11 + 2 C12)) (X − (C11 − C12))² (X − C44)³`. -/
theorem cubicVoigt_charpoly (c11 c12 c44 : ℝ) :
    (cubicVoigt c11 c12 c44).charpoly =
      (X - C (c11 + 2 * c12)) * (X - C (c11 - c12)) ^ 2 * (X - C c44) ^ 3 := by
  rw [cubicVoigt_eq_reindex_fromBlocks, charpoly_reindex, charpoly_fromBlocks_zero₁₂]
  have hA : (cubicNormalBlock c11 c12).charpoly =
      (X - C (c11 + 2 * c12)) * (X - C (c11 - c12)) ^ 2 := by
    rw [charpoly, det_fin_three]
    simp [cubicNormalBlock]
    simp only [C_ofNat]
    ring
  have hD : (c44 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).charpoly = (X - C c44) ^ 3 := by
    rw [charpoly, det_fin_three]
    simp
    ring
  rw [hA, hD]

/-- **Bulk modulus.** If the cubic stiffness matrix is positive definite, the bulk modulus
`B = (C11 + 2 C12)/3`, which is the Voigt bulk modulus of the cubic stiffness tensor, is positive. -/
theorem bulkModulus_pos_of_posDef {c11 c12 c44 : ℝ} (h : (cubicVoigt c11 c12 c44).PosDef) :
    OMAI.PhyslibBridge.Elasticity.voigtBulk (OMAI.PhyslibBridge.Elasticity.cubic c11 c12 c44) =
        (c11 + 2 * c12) / 3 ∧ 0 < (c11 + 2 * c12) / 3 := by
  refine ⟨OMAI.PhyslibBridge.Elasticity.voigtBulk_cubic c11 c12 c44, ?_⟩
  have := ((cubicVoigt_posDef_iff c11 c12 c44).mp h).2.1
  positivity

/-- **Failure of a Born condition.** If `C11 ≤ C12` the tetragonal strain `(1, −1, 0, 0, 0, 0)`
has non-positive energy. -/
theorem voigtEnergy_tetragonal_nonpos {c11 c12 : ℝ} (c44 : ℝ) (h : c11 ≤ c12) :
    ![(1 : ℝ), -1, 0, 0, 0, 0] ≠ 0 ∧
      voigtEnergy (cubicVoigt c11 c12 c44) ![1, -1, 0, 0, 0, 0] ≤ 0 := by
  refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
  unfold voigtEnergy
  rw [quad_eq]
  simp
  linarith

/-- **Link to the tensor form.** For a symmetric strain tensor `e`, the tensor contraction
`Σ C_abcd e_ab e_cd` of the cubic fourth-rank stiffness tensor equals `εᵀ C ε` for the Voigt
strain vector `ε = (e_xx, e_yy, e_zz, 2 e_yz, 2 e_xz, 2 e_xy)` and the cubic Voigt matrix. -/
theorem strainEnergy_cubic_eq (c11 c12 c44 : ℝ) {e : OMAI.PhyslibBridge.Elasticity.Tensor2}
    (he : OMAI.PhyslibBridge.Elasticity.Symmetric e) :
    OMAI.PhyslibBridge.Elasticity.strainEnergy (OMAI.PhyslibBridge.Elasticity.cubic c11 c12 c44) e =
      voigtStrain e ⬝ᵥ (cubicVoigt c11 c12 c44 *ᵥ voigtStrain e) := by
  have h10 := he 1 0
  have h20 := he 2 0
  have h21 := he 2 1
  rw [quad_eq]
  simp only [OMAI.PhyslibBridge.Elasticity.strainEnergy, OMAI.PhyslibBridge.Elasticity.cubic,
    OMAI.PhyslibBridge.Elasticity.kron, Fin.sum_univ_three, voigtStrain]
  simp
  rw [h10, h20, h21]
  ring

/-- **Born stability criteria (tensor form).** The cubic fourth-rank stiffness tensor stores
positive energy for every nonzero symmetric strain iff the Born conditions hold. -/
theorem cubic_posDef_iff (c11 c12 c44 : ℝ) :
    OMAI.PhyslibBridge.Elasticity.PosDef (OMAI.PhyslibBridge.Elasticity.cubic c11 c12 c44) ↔
      0 < c11 - c12 ∧ 0 < c11 + 2 * c12 ∧ 0 < c44 := by
  constructor
  · intro h
    apply born_of_quad
    intro x hx
    let e : OMAI.PhyslibBridge.Elasticity.Tensor2 :=
      !![x 0, x 5 / 2, x 4 / 2; x 5 / 2, x 1, x 3 / 2; x 4 / 2, x 3 / 2, x 2]
    have hes : OMAI.PhyslibBridge.Elasticity.Symmetric e := by
      intro a b; fin_cases a <;> fin_cases b <;> rfl
    have hv : voigtStrain e = x := by
      funext i; fin_cases i <;> simp [voigtStrain, e] <;> ring
    have hne : e ≠ 0 := by
      intro h0
      apply hx
      rw [← hv, h0]
      funext i; fin_cases i <;> simp [voigtStrain]
    have := h e hes hne
    rwa [strainEnergy_cubic_eq c11 c12 c44 hes, hv] at this
  · intro hB e he hne
    rw [strainEnergy_cubic_eq c11 c12 c44 he]
    apply quad_pos hB
    intro h0
    apply hne
    have h0' := fun i => congrFun h0 i
    have a := h0' 0; have b := h0' 1; have c := h0' 2
    have d := h0' 3; have f := h0' 4; have g := h0' 5
    simp [voigtStrain] at a b c d f g
    funext i j
    fin_cases i <;> fin_cases j <;> simp_all [he 1 0, he 2 0, he 2 1]

end Coelestis.Elasticity
