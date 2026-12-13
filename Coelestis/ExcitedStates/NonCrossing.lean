import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# ES-05 · von Neumann–Wigner non-crossing rule, two-level local form (proof)

Proofs of the statements in `CoelestisStatements/ExcitedStates/NonCrossing.lean`, under the same
names. Catalogue id ES-05.

**Proof sketch.** Expanding the determinant, the characteristic polynomial of
`[[a, b], [b̄, d]]` is `(z − a)(z − d) − |b|²`, which factors as `(z − E₋)(z − E₊)` with
`E± = (a + d)/2 ± √((a − d)² + 4|b|²)/2`, because `E₋ + E₊ = a + d` and
`E₋ E₊ = ((a + d)² − (a − d)² − 4|b|²)/4 = ad − |b|²`. So the spectrum is `{E₋, E₊}`, and it is a
single point exactly when `E₋ = E₊`, that is when the square root vanishes. A sum of squares
`(a − d)² + 4(Re b)² + 4(Im b)²` vanishes exactly when each term does. Reading off the entries
of `c • 1` gives the scalar form. The real symmetric case is the same computation with `b` real.
-/

namespace Coelestis.ExcitedStates

open Matrix

/-! ### Real symmetric two-level Hamiltonian -/

/-- The real symmetric two-level Hamiltonian `[[a, b], [b, d]]`. -/
def realTwoLevel (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, d]

/-- Lower eigenvalue `(a + d)/2 − √((a − d)² + 4b²)/2` of `realTwoLevel a b d`. -/
noncomputable def realLower (a b d : ℝ) : ℝ := (a + d) / 2 - √((a - d) ^ 2 + 4 * b ^ 2) / 2

/-- Upper eigenvalue `(a + d)/2 + √((a − d)² + 4b²)/2` of `realTwoLevel a b d`. -/
noncomputable def realUpper (a b d : ℝ) : ℝ := (a + d) / 2 + √((a - d) ^ 2 + 4 * b ^ 2) / 2

/-- `realTwoLevel a b d` is symmetric. -/
theorem realTwoLevel_isSymm (a b d : ℝ) : (realTwoLevel a b d).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The spectrum of the real two-level Hamiltonian is `{E₋, E₊}`. -/
theorem realTwoLevel_spectrum (a b d E : ℝ) :
    E ∈ spectrum ℝ (realTwoLevel a b d) ↔ E = realLower a b d ∨ E = realUpper a b d := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    Matrix.det_fin_two]
  change (E - a) * (E - d) - (0 - b) * (0 - b) = 0 ↔ _
  have hs := Real.sq_sqrt (show 0 ≤ (a - d) ^ 2 + 4 * b ^ 2 by positivity)
  have hfac : (E - a) * (E - d) - (0 - b) * (0 - b)
      = (E - realLower a b d) * (E - realUpper a b d) := by
    unfold realLower realUpper
    linear_combination (1 / 4 : ℝ) * hs
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The gap between the two real eigenvalues is `√((a − d)² + 4b²)`. -/
theorem realTwoLevel_gap (a b d : ℝ) :
    realUpper a b d - realLower a b d = √((a - d) ^ 2 + 4 * b ^ 2) := by
  unfold realLower realUpper
  ring

/-- **Non-crossing rule, real symmetric case.** The spectrum of `[[a, b], [b, d]]` is a single
point exactly when the two real conditions `a = d` and `b = 0` hold. -/
theorem realTwoLevel_degenerate_iff (a b d : ℝ) :
    (∃ E : ℝ, spectrum ℝ (realTwoLevel a b d) = {E}) ↔ a = d ∧ b = 0 := by
  have hlo : realLower a b d ∈ spectrum ℝ (realTwoLevel a b d) :=
    (realTwoLevel_spectrum a b d _).mpr (Or.inl rfl)
  have hup : realUpper a b d ∈ spectrum ℝ (realTwoLevel a b d) :=
    (realTwoLevel_spectrum a b d _).mpr (Or.inr rfl)
  have hgap := realTwoLevel_gap a b d
  have hs := Real.sq_sqrt (show 0 ≤ (a - d) ^ 2 + 4 * b ^ 2 by positivity)
  constructor
  · rintro ⟨E, hE⟩
    rw [hE, Set.mem_singleton_iff] at hlo hup
    have hz : √((a - d) ^ 2 + 4 * b ^ 2) = 0 := by linarith
    rw [hz] at hs
    constructor <;> nlinarith [sq_nonneg (a - d), sq_nonneg b]
  · rintro ⟨rfl, rfl⟩
    refine ⟨realLower a 0 a, Set.ext fun E => ?_⟩
    rw [realTwoLevel_spectrum, Set.mem_singleton_iff]
    have heq : realUpper a 0 a = realLower a 0 a := by
      unfold realLower realUpper; simp
    rw [heq, or_self]

/-- **Scalar form, real case.** The two conditions say exactly that the Hamiltonian is a real
multiple of the identity. -/
theorem realTwoLevel_scalar_iff (a b d : ℝ) :
    (∃ c : ℝ, realTwoLevel a b d = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ↔ a = d ∧ b = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h01 := congrFun (congrFun hc 0) 1
    have h11 := congrFun (congrFun hc 1) 1
    simp [realTwoLevel] at h00 h01 h11
    exact ⟨h00.trans h11.symm, h01⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨a, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realTwoLevel]

/-! ### Complex Hermitian two-level Hamiltonian -/

/-- The complex Hermitian two-level Hamiltonian `[[a, b], [b̄, d]]` with real diagonal `a, d`
and complex coupling `b`. -/
def hermTwoLevel (a d : ℝ) (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), b; star b, (d : ℂ)]

/-- Lower eigenvalue `(a + d)/2 − √((a − d)² + 4|b|²)/2` of `hermTwoLevel a d b`. -/
noncomputable def hermLower (a d : ℝ) (b : ℂ) : ℝ :=
  (a + d) / 2 - √((a - d) ^ 2 + 4 * Complex.normSq b) / 2

/-- Upper eigenvalue `(a + d)/2 + √((a − d)² + 4|b|²)/2` of `hermTwoLevel a d b`. -/
noncomputable def hermUpper (a d : ℝ) (b : ℂ) : ℝ :=
  (a + d) / 2 + √((a - d) ^ 2 + 4 * Complex.normSq b) / 2

/-- `hermTwoLevel a d b` is Hermitian. -/
theorem hermTwoLevel_isHermitian (a d : ℝ) (b : ℂ) : (hermTwoLevel a d b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermTwoLevel]

/-- The spectrum of the Hermitian two-level Hamiltonian is `{E₋, E₊}`, both real. -/
theorem hermTwoLevel_spectrum (a d : ℝ) (b z : ℂ) :
    z ∈ spectrum ℂ (hermTwoLevel a d b) ↔
      z = (hermLower a d b : ℂ) ∨ z = (hermUpper a d b : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    Matrix.det_fin_two]
  change (z - a) * (z - d) - (0 - b) * (0 - star b) = 0 ↔ _
  have hs := Real.sq_sqrt (show 0 ≤ (a - d) ^ 2 + 4 * Complex.normSq b by
    have := Complex.normSq_nonneg b; positivity)
  have hsum : (hermLower a d b : ℂ) + hermUpper a d b = a + d := by
    have : hermLower a d b + hermUpper a d b = a + d := by unfold hermLower hermUpper; ring
    exact_mod_cast this
  have hprod : (hermLower a d b : ℂ) * hermUpper a d b = a * d - (Complex.normSq b : ℂ) := by
    have : hermLower a d b * hermUpper a d b = a * d - Complex.normSq b := by
      unfold hermLower hermUpper
      linear_combination (-1 / 4 : ℝ) * hs
    exact_mod_cast this
  have hbb : b * star b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  have hfac : (z - a) * (z - d) - (0 - b) * (0 - star b)
      = (z - hermLower a d b) * (z - hermUpper a d b) := by
    linear_combination z * hsum - hprod - hbb
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The gap between the two Hermitian eigenvalues is `√((a − d)² + 4|b|²)`. -/
theorem hermTwoLevel_gap (a d : ℝ) (b : ℂ) :
    hermUpper a d b - hermLower a d b = √((a - d) ^ 2 + 4 * Complex.normSq b) := by
  unfold hermLower hermUpper
  ring

/-- **Non-crossing rule, Hermitian case.** The spectrum of `[[a, b], [b̄, d]]` is a single point
exactly when the three real conditions `a = d`, `Re b = 0` and `Im b = 0` hold. -/
theorem hermTwoLevel_degenerate_iff (a d : ℝ) (b : ℂ) :
    (∃ E : ℂ, spectrum ℂ (hermTwoLevel a d b) = {E}) ↔ a = d ∧ b.re = 0 ∧ b.im = 0 := by
  have hlo : (hermLower a d b : ℂ) ∈ spectrum ℂ (hermTwoLevel a d b) :=
    (hermTwoLevel_spectrum a d b _).mpr (Or.inl rfl)
  have hup : (hermUpper a d b : ℂ) ∈ spectrum ℂ (hermTwoLevel a d b) :=
    (hermTwoLevel_spectrum a d b _).mpr (Or.inr rfl)
  have hgap := hermTwoLevel_gap a d b
  have hs := Real.sq_sqrt (show 0 ≤ (a - d) ^ 2 + 4 * Complex.normSq b by
    have := Complex.normSq_nonneg b; positivity)
  rw [Complex.normSq_apply] at hs hgap
  constructor
  · rintro ⟨E, hE⟩
    rw [hE, Set.mem_singleton_iff] at hlo hup
    have hEq : hermLower a d b = hermUpper a d b := by exact_mod_cast hlo.trans hup.symm
    have hz : √((a - d) ^ 2 + 4 * (b.re * b.re + b.im * b.im)) = 0 := by linarith
    rw [hz] at hs
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (a - d), sq_nonneg b.re, sq_nonneg b.im]
  · rintro ⟨rfl, hre, him⟩
    have hb : b = 0 := Complex.ext hre him
    subst hb
    refine ⟨(hermLower a a 0 : ℂ), Set.ext fun z => ?_⟩
    rw [hermTwoLevel_spectrum, Set.mem_singleton_iff]
    have heq : hermUpper a a 0 = hermLower a a 0 := by
      unfold hermLower hermUpper; simp
    rw [heq, or_self]

/-- **Scalar form, Hermitian case.** The three conditions say exactly that the Hamiltonian is a
real multiple of the identity. -/
theorem hermTwoLevel_scalar_iff (a d : ℝ) (b : ℂ) :
    (∃ c : ℝ, hermTwoLevel a d b = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      a = d ∧ b.re = 0 ∧ b.im = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h01 := congrFun (congrFun hc 0) 1
    have h11 := congrFun (congrFun hc 1) 1
    simp [hermTwoLevel] at h00 h01 h11
    subst h01
    exact ⟨by exact_mod_cast h00.trans h11.symm, rfl, rfl⟩
  · rintro ⟨rfl, hre, him⟩
    have hb : b = 0 := Complex.ext hre him
    subst hb
    refine ⟨a, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hermTwoLevel]

end Coelestis.ExcitedStates
