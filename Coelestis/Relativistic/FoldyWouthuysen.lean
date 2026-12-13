import Coelestis.Relativistic.DiracSpectrum

/-!
# RQ-04 · Foldy–Wouthuysen transformation of the free Dirac Hamiltonian (proof)

Proofs of the statements in `CoelestisStatements/Relativistic/FoldyWouthuysen.lean`, under the
same names. Catalogue id RQ-04.

**Theory.** For a free spin-½ particle of momentum `p`, Foldy and Wouthuysen (1950) gave an
explicit unitary `U` that brings the Dirac Hamiltonian `H(p) = c α·p + β m c²` of RQ-02 to the
block-diagonal form `U H(p) U† = β E_p`, with `E_p = √(c²|p|² + m²c⁴)`. In the Dirac
representation `β = diag(1, 1, −1, −1)`, so the transformed Hamiltonian acts as `+E_p` on the
upper two components (positive-energy, "electronic" states) and as `−E_p` on the lower two
(negative-energy states): positive and negative energies are separated exactly, with no
expansion in `1/c` or `1/m`.

**Which form of `U`.** We use the closed algebraic form
`U = (E_p + m c² + c β α·p) / √(2 E_p (E_p + m c²))`. It equals the exponential
`exp(β α·p̂ θ/2) = cos(θ/2) + sin(θ/2) β α·p̂` with `tan θ = |p|/(m c)`, because
`(β α·p̂)² = −1`, `cos(θ/2) = √((E_p + m c²)/(2E_p))` and `sin(θ/2) = c|p|/√(2E_p(E_p + m c²))`;
that equality is not stated in Lean. The closed form needs no matrix exponential and no case
split: at `p = 0` it gives `U = 1` (`foldyWouthuysen_zero`).

**Setting.** Finite-dimensional, one fixed momentum `p ∈ ℝ³` (`EuclideanSpace ℝ (Fin 3)`), `4 × 4`
complex matrices, the explicit Dirac-representation matrices `diracAlpha`, `diracBeta`,
`diracHamiltonian` and `diracEnergy` of RQ-02 (`Relativistic/DiracSpectrum.lean`), reused here.
`α·p = Σᵢ pᵢ αᵢ` is `diracAlphaDot p`; `Uᴴ` is the conjugate transpose. Hypotheses: mass
`m > 0` and speed of light `c > 0` (so `E_p ≥ m c² > 0` and the normalization is well defined).
The algebraic facts about `α·p` hold for every `p` without hypotheses.

**Statements.**
1. `(α·p)² = |p|²`, `{β, α·p} = 0`, `(β α·p)² = −|p|²`, and `(β α·p)ᴴ = −β α·p`.
2. `U` is unitary: `U Uᴴ = 1 = Uᴴ U` (and `U ∈ Matrix.unitaryGroup`).
3. Main theorem: `U H(p) Uᴴ = E_p β`.
4. Corollaries: `U H Uᴴ` has zero off-diagonal `2 × 2` blocks, equals `E_p · 1₂` on the upper
   block and `−E_p · 1₂` on the lower block.
5. `U = 1` at `p = 0`.

**Not covered here.** External electromagnetic fields: the Foldy–Wouthuysen series in powers of
`1/m`, the Darwin and spin–orbit terms, the Pauli reduction (RQ-03, RQ-05); the exponential
form `exp(β α·p̂ θ/2)` itself; the nonrelativistic expansion `E_p = mc² + p²/(2m) + …`;
position-space operators (Newton–Wigner position, Zitterbewegung); massless particles (`m = 0`,
where the closed form is still defined for `p ≠ 0` but not treated here).

**Proof sketch.** Write `K = β α·p`. From the RQ-02 Clifford relations, `K² = −|p|²`,
`Kᴴ = −K` and `β K = −K β`, and `H = β (m c² + c K)`. Matrices `u + vK` multiply like complex
numbers with `K² = −|p|²`, and `(u + vK) β = β (u − vK)`. Hence, with `a = E_p + m c²`,
`U Uᴴ ∝ (a + cK)(a − cK) = a² + c²|p|² = 2 E_p a` and
`U H Uᴴ ∝ β (a − cK)(m c² + cK)(a − cK) = β · 2 E_p² a`, using `c²|p|² = E_p² − m²c⁴`;
the normalization `1/(2 E_p a)` turns these into `1` and `E_p β`.
-/

namespace Coelestis.Relativistic

open Matrix Complex

/-- `α·p = Σᵢ pᵢ αᵢ`, the Dirac matrices contracted with the momentum (a `4 × 4` matrix). -/
noncomputable def diracAlphaDot (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ i, ((p i : ℝ) : ℂ) • diracAlpha i

/-- The free-particle Foldy–Wouthuysen unitary in closed form,
`U = (E_p + m c² + c β α·p) / √(2 E_p (E_p + m c²))`. -/
noncomputable def foldyWouthuysen (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (((Real.sqrt (2 * diracEnergy c m p * (diracEnergy c m p + m * c ^ 2)))⁻¹ : ℝ) : ℂ) •
    (((diracEnergy c m p + m * c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      (c : ℂ) • (diracBeta * diracAlphaDot p))

private theorem diracAlphaDot_eq (p : EuclideanSpace ℝ (Fin 3)) :
    diracAlphaDot p = diracHamiltonian 1 0 p := by
  simp [diracHamiltonian, diracAlphaDot]

/-- `(α·p)² = |p|² · 1`. -/
theorem diracAlphaDot_mul_self (p : EuclideanSpace ℝ (Fin 3)) :
    diracAlphaDot p * diracAlphaDot p = ((‖p‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [diracAlphaDot_eq, diracHamiltonian_mul_self]; simp

/-- `α·p` is Hermitian. -/
theorem diracAlphaDot_isHermitian (p : EuclideanSpace ℝ (Fin 3)) :
    (diracAlphaDot p).IsHermitian := by
  rw [diracAlphaDot_eq]; exact diracHamiltonian_isHermitian 1 0 p

/-- `β` anticommutes with `α·p`: `β (α·p) + (α·p) β = 0`. -/
theorem diracBeta_diracAlphaDot_anticomm (p : EuclideanSpace ℝ (Fin 3)) :
    diracBeta * diracAlphaDot p + diracAlphaDot p * diracBeta = 0 := by
  simp only [diracAlphaDot, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [add_comm, diracAlpha_diracBeta_anticomm, smul_zero]

private theorem diracBeta_isHermitian : diracBeta.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [diracBeta]

private theorem alphaDot_mul_beta (p : EuclideanSpace ℝ (Fin 3)) :
    diracAlphaDot p * diracBeta = -(diracBeta * diracAlphaDot p) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, diracBeta_diracAlphaDot_anticomm]

/-- **The FW generator squares to minus `|p|²`.** `(β α·p)² = −|p|² · 1`. -/
theorem diracBeta_mul_diracAlphaDot_mul_self (p : EuclideanSpace ℝ (Fin 3)) :
    (diracBeta * diracAlphaDot p) * (diracBeta * diracAlphaDot p) =
      -(((‖p‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
  calc (diracBeta * diracAlphaDot p) * (diracBeta * diracAlphaDot p)
      = diracBeta * (diracAlphaDot p * diracBeta) * diracAlphaDot p := by simp only [mul_assoc]
    _ = -(diracBeta * diracBeta * (diracAlphaDot p * diracAlphaDot p)) := by
        rw [alphaDot_mul_beta]; noncomm_ring
    _ = _ := by rw [diracBeta_mul_self, one_mul, diracAlphaDot_mul_self]

/-- `β α·p` is anti-Hermitian: `(β α·p)ᴴ = −β α·p`. -/
theorem conjTranspose_diracBeta_mul_diracAlphaDot (p : EuclideanSpace ℝ (Fin 3)) :
    (diracBeta * diracAlphaDot p)ᴴ = -(diracBeta * diracAlphaDot p) := by
  rw [conjTranspose_mul, (diracAlphaDot_isHermitian p).eq, diracBeta_isHermitian.eq,
    alphaDot_mul_beta]

/-! ### Algebra of `u • 1 + v • K` with `K² = -ρ` -/

section Pencil
variable {K B : Matrix (Fin 4) (Fin 4) ℂ} {ρ : ℂ}

private theorem pencil_mul (hK : K * K = -(ρ • (1 : Matrix (Fin 4) (Fin 4) ℂ))) (u v u' v' : ℂ) :
    (u • (1 : Matrix (Fin 4) (Fin 4) ℂ) + v • K) * (u' • 1 + v' • K) =
      (u * u' - ρ * v * v') • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (u * v' + v * u') • K := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hK, smul_neg,
    smul_smul]
  module

private theorem pencil_mul_B (hBK : B * K = -(K * B)) (u v : ℂ) :
    (u • (1 : Matrix (Fin 4) (Fin 4) ℂ) + v • K) * B = B * (u • 1 + (-v) • K) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_neg, hBK,
    smul_neg, neg_smul, neg_neg]

end Pencil

private theorem diracEnergy_sq' (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    diracEnergy c m p ^ 2 = c ^ 2 * ‖p‖ ^ 2 + m ^ 2 * c ^ 4 :=
  Real.sq_sqrt (by positivity)

private theorem diracEnergy_pos {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) : 0 < diracEnergy c m p :=
  Real.sqrt_pos.mpr (by positivity)

private theorem diracHamiltonian_eq_alphaDot (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    diracHamiltonian c m p =
      diracBeta * (((m * c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (c : ℂ) • (diracBeta * diracAlphaDot p)) := by
  rw [mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, diracBeta_mul_self, one_mul, mul_one,
    diracHamiltonian, diracAlphaDot, Finset.smul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← Complex.ofReal_mul]

private theorem conjTranspose_foldyWouthuysen (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (foldyWouthuysen c m p)ᴴ =
      (((Real.sqrt (2 * diracEnergy c m p * (diracEnergy c m p + m * c ^ 2)))⁻¹ : ℝ) : ℂ) •
        (((diracEnergy c m p + m * c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
          (-(c : ℂ)) • (diracBeta * diracAlphaDot p)) := by
  rw [foldyWouthuysen, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_one, conjTranspose_diracBeta_mul_diracAlphaDot]
  simp


private theorem fw_unitary_core {K : Matrix (Fin 4) (Fin 4) ℂ} {ρ c E μ : ℝ}
    (hK : K * K = -((ρ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) (hE : 0 < E) (hμ : 0 < μ)
    (hrel : c ^ 2 * ρ + μ ^ 2 = E ^ 2) :
    (((Real.sqrt (2 * E * (E + μ)))⁻¹ : ℝ) : ℂ) •
        (((E + μ : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (c : ℂ) • K) *
      ((((Real.sqrt (2 * E * (E + μ)))⁻¹ : ℝ) : ℂ) •
        (((E + μ : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (-(c : ℂ)) • K)) = 1 := by
  have hN : Real.sqrt (2 * E * (E + μ)) * Real.sqrt (2 * E * (E + μ)) = 2 * E * (E + μ) :=
    Real.mul_self_sqrt (by positivity)
  have hN0 : Real.sqrt (2 * E * (E + μ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrelC : (c : ℂ) ^ 2 * (ρ : ℂ) + (μ : ℂ) ^ 2 = (E : ℂ) ^ 2 := by exact_mod_cast hrel
  have hv : ((E + μ : ℝ) : ℂ) * (-(c : ℂ)) + (c : ℂ) * ((E + μ : ℝ) : ℂ) = 0 := by ring
  have hu : ((E + μ : ℝ) : ℂ) * ((E + μ : ℝ) : ℂ) - (ρ : ℂ) * (c : ℂ) * (-(c : ℂ)) =
      ((2 * E * (E + μ) : ℝ) : ℂ) := by
    push_cast; linear_combination hrelC
  have hr : (((Real.sqrt (2 * E * (E + μ)))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 * E * (E + μ)))⁻¹ : ℝ) : ℂ) * ((2 * E * (E + μ) : ℝ) : ℂ) = 1 := by
    have : (Real.sqrt (2 * E * (E + μ)))⁻¹ * (Real.sqrt (2 * E * (E + μ)))⁻¹ *
        (2 * E * (E + μ)) = 1 := by
      generalize Real.sqrt (2 * E * (E + μ)) = N at hN hN0 ⊢
      rw [← hN]; field_simp
    exact_mod_cast this
  rw [smul_mul_smul_comm, pencil_mul hK, hv, zero_smul, add_zero, smul_smul, hu, hr, one_smul]

private theorem fw_conj_core {K B : Matrix (Fin 4) (Fin 4) ℂ} {ρ c E μ : ℝ}
    (hK : K * K = -((ρ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) (hBK : B * K = -(K * B))
    (hE : 0 < E) (hμ : 0 < μ) (hrel : c ^ 2 * ρ + μ ^ 2 = E ^ 2) :
    (((Real.sqrt (2 * E * (E + μ)))⁻¹ : ℝ) : ℂ) •
        (((E + μ : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (c : ℂ) • K) *
      (B * ((μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (c : ℂ) • K)) *
      ((((Real.sqrt (2 * E * (E + μ)))⁻¹ : ℝ) : ℂ) •
        (((E + μ : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (-(c : ℂ)) • K)) =
      (E : ℂ) • B := by
  set r : ℂ := (((Real.sqrt (2 * E * (E + μ)))⁻¹ : ℝ) : ℂ) with hrdef
  set a : ℂ := ((E + μ : ℝ) : ℂ) with hadef
  have hN : Real.sqrt (2 * E * (E + μ)) * Real.sqrt (2 * E * (E + μ)) = 2 * E * (E + μ) :=
    Real.mul_self_sqrt (by positivity)
  have hN0 : Real.sqrt (2 * E * (E + μ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrelC : (c : ℂ) ^ 2 * (ρ : ℂ) + (μ : ℂ) ^ 2 = (E : ℂ) ^ 2 := by exact_mod_cast hrel
  have hr : r * r * ((2 * E ^ 2 * (E + μ) : ℝ) : ℂ) = (E : ℂ) := by
    have : (Real.sqrt (2 * E * (E + μ)))⁻¹ * (Real.sqrt (2 * E * (E + μ)))⁻¹ *
        (2 * E ^ 2 * (E + μ)) = E := by
      rw [show 2 * E ^ 2 * (E + μ) = (2 * E * (E + μ)) * E by ring]
      generalize Real.sqrt (2 * E * (E + μ)) = N at hN hN0 ⊢
      rw [← hN]; field_simp
    rw [hrdef]; exact_mod_cast this
  have key : ∀ u v : ℂ, v = 0 → u = ((2 * E ^ 2 * (E + μ) : ℝ) : ℂ) →
      (r * r) • (B * (u • (1 : Matrix (Fin 4) (Fin 4) ℂ) + v • K)) = (E : ℂ) • B := by
    rintro u v rfl rfl
    rw [zero_smul, add_zero, mul_smul_comm, mul_one, smul_smul, hr]
  calc _ = (r * r) • ((a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (c : ℂ) • K) * B *
        ((μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (c : ℂ) • K) *
        (a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (-(c : ℂ)) • K)) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    _ = (r * r) • (B * ((a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (-(c : ℂ)) • K) *
        ((μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (c : ℂ) • K) *
        (a • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (-(c : ℂ)) • K))) := by
        rw [pencil_mul_B hBK]; simp only [mul_assoc]
    _ = _ := by
        rw [pencil_mul hK, pencil_mul hK]
        apply key
        · rw [hadef]; push_cast; linear_combination (-(c : ℂ)) * hrelC
        · rw [hadef]; push_cast; linear_combination (2 * ((E : ℂ) + μ) - μ) * hrelC


private theorem diracBeta_mul_K (p : EuclideanSpace ℝ (Fin 3)) :
    diracBeta * (diracBeta * diracAlphaDot p) = -((diracBeta * diracAlphaDot p) * diracBeta) := by
  rw [← mul_assoc, diracBeta_mul_self, one_mul, mul_assoc, alphaDot_mul_beta, mul_neg,
    ← mul_assoc, diracBeta_mul_self, one_mul, neg_neg]

private theorem diracEnergy_rel (c m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    c ^ 2 * ‖p‖ ^ 2 + (m * c ^ 2) ^ 2 = diracEnergy c m p ^ 2 := by
  rw [diracEnergy_sq']; ring

/-- **Unitarity**, first half: `U Uᴴ = 1`. -/
theorem foldyWouthuysen_mul_conjTranspose {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) :
    foldyWouthuysen c m p * (foldyWouthuysen c m p)ᴴ = 1 := by
  rw [conjTranspose_foldyWouthuysen, foldyWouthuysen]
  exact fw_unitary_core (diracBeta_mul_diracAlphaDot_mul_self p) (diracEnergy_pos hm hc p)
    (by positivity) (diracEnergy_rel c m p)

/-- **Unitarity**, second half: `Uᴴ U = 1`. -/
theorem conjTranspose_mul_foldyWouthuysen {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) :
    (foldyWouthuysen c m p)ᴴ * foldyWouthuysen c m p = 1 := by
  rw [conjTranspose_foldyWouthuysen, foldyWouthuysen]
  have h := fw_unitary_core (K := diracBeta * diracAlphaDot p) (ρ := ‖p‖ ^ 2) (c := -c)
    (E := diracEnergy c m p) (μ := m * c ^ 2) (diracBeta_mul_diracAlphaDot_mul_self p)
    (diracEnergy_pos hm hc p) (by positivity) (by rw [neg_sq]; exact diracEnergy_rel c m p)
  rw [Complex.ofReal_neg, neg_neg] at h
  exact h

/-- `U` lies in Mathlib's unitary group `U(4)`. -/
theorem foldyWouthuysen_mem_unitaryGroup {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) :
    foldyWouthuysen c m p ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact foldyWouthuysen_mul_conjTranspose hm hc p

/-- **Foldy–Wouthuysen, exact block diagonalization of the free Dirac Hamiltonian.**
`U H(p) Uᴴ = E_p β` for `m > 0`, `c > 0`. -/
theorem foldyWouthuysen_conj_diracHamiltonian {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) :
    foldyWouthuysen c m p * diracHamiltonian c m p * (foldyWouthuysen c m p)ᴴ =
      (diracEnergy c m p : ℂ) • diracBeta := by
  rw [conjTranspose_foldyWouthuysen, diracHamiltonian_eq_alphaDot, foldyWouthuysen]
  exact fw_conj_core (diracBeta_mul_diracAlphaDot_mul_self p) (diracBeta_mul_K p)
    (diracEnergy_pos hm hc p) (by positivity) (diracEnergy_rel c m p)

/-- **No coupling between the blocks.** Entries of `U H Uᴴ` linking the upper components
`{0, 1}` and the lower components `{2, 3}` vanish. -/
theorem foldyWouthuysen_conj_offDiagonal {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) (hi : i < 2) (hj : 2 ≤ j) :
    (foldyWouthuysen c m p * diracHamiltonian c m p * (foldyWouthuysen c m p)ᴴ) i j = 0 ∧
      (foldyWouthuysen c m p * diracHamiltonian c m p * (foldyWouthuysen c m p)ᴴ) j i = 0 := by
  rw [foldyWouthuysen_conj_diracHamiltonian hm hc p]
  revert hi hj
  fin_cases i <;> fin_cases j <;> simp [diracBeta]

/-- **Upper (positive-energy) block** of `U H Uᴴ` is `E_p · 1₂`. -/
theorem foldyWouthuysen_conj_upper {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) (hi : i < 2) (hj : j < 2) :
    (foldyWouthuysen c m p * diracHamiltonian c m p * (foldyWouthuysen c m p)ᴴ) i j =
      if i = j then (diracEnergy c m p : ℂ) else 0 := by
  rw [foldyWouthuysen_conj_diracHamiltonian hm hc p]
  revert hi hj
  fin_cases i <;> fin_cases j <;> simp [diracBeta]

/-- **Lower (negative-energy) block** of `U H Uᴴ` is `−E_p · 1₂`. -/
theorem foldyWouthuysen_conj_lower {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    (foldyWouthuysen c m p * diracHamiltonian c m p * (foldyWouthuysen c m p)ᴴ) i j =
      if i = j then -(diracEnergy c m p : ℂ) else 0 := by
  rw [foldyWouthuysen_conj_diracHamiltonian hm hc p]
  revert hi hj
  fin_cases i <;> fin_cases j <;> simp [diracBeta]

/-- At rest (`p = 0`) the transformation is the identity. -/
theorem foldyWouthuysen_zero {c m : ℝ} (hm : 0 < m) (hc : 0 < c) :
    foldyWouthuysen c m 0 = 1 := by
  have hμ : 0 < m * c ^ 2 := by positivity
  have hE : diracEnergy c m 0 = m * c ^ 2 := by
    rw [diracEnergy, norm_zero, show c ^ 2 * 0 ^ 2 + m ^ 2 * c ^ 4 = (m * c ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq hμ.le
  have hA : diracAlphaDot 0 = 0 := by simp [diracAlphaDot]
  rw [foldyWouthuysen, hA, hE, mul_zero, smul_zero, add_zero, smul_smul,
    show 2 * (m * c ^ 2) * (m * c ^ 2 + m * c ^ 2) = (m * c ^ 2 + m * c ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity), ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity),
    Complex.ofReal_one, one_smul]

end Coelestis.Relativistic
