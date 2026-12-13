import CoelestisStatements.Relativistic.DiracSpectrum

/-!
# RQ-04 · Foldy–Wouthuysen transformation of the free Dirac Hamiltonian (statement)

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

**Catalogue id** RQ-04.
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

/-- `(α·p)² = |p|² · 1`. -/
theorem diracAlphaDot_mul_self (p : EuclideanSpace ℝ (Fin 3)) :
    diracAlphaDot p * diracAlphaDot p = ((‖p‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  sorry

/-- `α·p` is Hermitian. -/
theorem diracAlphaDot_isHermitian (p : EuclideanSpace ℝ (Fin 3)) :
    (diracAlphaDot p).IsHermitian := by
  sorry

/-- `β` anticommutes with `α·p`: `β (α·p) + (α·p) β = 0`. -/
theorem diracBeta_diracAlphaDot_anticomm (p : EuclideanSpace ℝ (Fin 3)) :
    diracBeta * diracAlphaDot p + diracAlphaDot p * diracBeta = 0 := by
  sorry

/-- **The FW generator squares to minus `|p|²`.** `(β α·p)² = −|p|² · 1`. -/
theorem diracBeta_mul_diracAlphaDot_mul_self (p : EuclideanSpace ℝ (Fin 3)) :
    (diracBeta * diracAlphaDot p) * (diracBeta * diracAlphaDot p) =
      -(((‖p‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
  sorry

/-- `β α·p` is anti-Hermitian: `(β α·p)ᴴ = −β α·p`. -/
theorem conjTranspose_diracBeta_mul_diracAlphaDot (p : EuclideanSpace ℝ (Fin 3)) :
    (diracBeta * diracAlphaDot p)ᴴ = -(diracBeta * diracAlphaDot p) := by
  sorry

/-- **Unitarity**, first half: `U Uᴴ = 1`. -/
theorem foldyWouthuysen_mul_conjTranspose {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) :
    foldyWouthuysen c m p * (foldyWouthuysen c m p)ᴴ = 1 := by
  sorry

/-- **Unitarity**, second half: `Uᴴ U = 1`. -/
theorem conjTranspose_mul_foldyWouthuysen {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) :
    (foldyWouthuysen c m p)ᴴ * foldyWouthuysen c m p = 1 := by
  sorry

/-- `U` lies in Mathlib's unitary group `U(4)`. -/
theorem foldyWouthuysen_mem_unitaryGroup {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) :
    foldyWouthuysen c m p ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  sorry

/-- **Foldy–Wouthuysen, exact block diagonalization of the free Dirac Hamiltonian.**
`U H(p) Uᴴ = E_p β` for `m > 0`, `c > 0`. -/
theorem foldyWouthuysen_conj_diracHamiltonian {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) :
    foldyWouthuysen c m p * diracHamiltonian c m p * (foldyWouthuysen c m p)ᴴ =
      (diracEnergy c m p : ℂ) • diracBeta := by
  sorry

/-- **No coupling between the blocks.** Entries of `U H Uᴴ` linking the upper components
`{0, 1}` and the lower components `{2, 3}` vanish. -/
theorem foldyWouthuysen_conj_offDiagonal {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) (hi : i < 2) (hj : 2 ≤ j) :
    (foldyWouthuysen c m p * diracHamiltonian c m p * (foldyWouthuysen c m p)ᴴ) i j = 0 ∧
      (foldyWouthuysen c m p * diracHamiltonian c m p * (foldyWouthuysen c m p)ᴴ) j i = 0 := by
  sorry

/-- **Upper (positive-energy) block** of `U H Uᴴ` is `E_p · 1₂`. -/
theorem foldyWouthuysen_conj_upper {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) (hi : i < 2) (hj : j < 2) :
    (foldyWouthuysen c m p * diracHamiltonian c m p * (foldyWouthuysen c m p)ᴴ) i j =
      if i = j then (diracEnergy c m p : ℂ) else 0 := by
  sorry

/-- **Lower (negative-energy) block** of `U H Uᴴ` is `−E_p · 1₂`. -/
theorem foldyWouthuysen_conj_lower {c m : ℝ} (hm : 0 < m) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    (foldyWouthuysen c m p * diracHamiltonian c m p * (foldyWouthuysen c m p)ᴴ) i j =
      if i = j then -(diracEnergy c m p : ℂ) else 0 := by
  sorry

/-- At rest (`p = 0`) the transformation is the identity. -/
theorem foldyWouthuysen_zero {c m : ℝ} (hm : 0 < m) (hc : 0 < c) :
    foldyWouthuysen c m 0 = 1 := by
  sorry

end Coelestis.Relativistic
