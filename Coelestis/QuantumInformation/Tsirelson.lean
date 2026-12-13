import QIT.Nonlocality.Tsirelson

/-!
# QI-11.2–11.4 · Sharp Tsirelson bound and the PR box

For finite-dimensional quantum realizations with binary local POVMs, Lean-QIT's
contraction model bounds the CHSH value above. Negating both of Alice's
observables preserves the contraction conditions and reverses the CHSH value,
giving the lower bound. The no-signaling Popescu–Rohrlich box has CHSH value 4,
while the singlet attains the quantum bound by the four traces below.
-/

namespace Coelestis.QuantumInformation

open QIT.Bell

private theorem contraction_neg_value_le_two_mul_sqrt_two {HA HB : Type*}
    [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
    (M : CHSH.ContractionModel HA HB) : -M.value ≤ 2 * Real.sqrt 2 := by
  let flipped : CHSH.ContractionModel HA HB :=
    { M with
      alice := fun x => -M.alice x
      alice_isHermitian := fun x => (M.alice_isHermitian x).neg
      alice_contracts := fun x => by
        simpa only [neg_mul, mul_neg, neg_neg] using M.alice_contracts x }
  have flipped_correlator (x y : Fin 2) : flipped.correlator x y = -M.correlator x y := by
    have flipped_joint : flipped.jointObservable x y = -M.jointObservable x y := by
      apply Matrix.ext
      rintro ⟨ia, ib⟩ ⟨ja, jb⟩
      exact neg_mul (M.alice x ia ja) (M.bob y ib jb)
    simp only [CHSH.ContractionModel.correlator, flipped_joint, mul_neg,
      Matrix.trace_neg, Complex.neg_re]
    rfl
  have flipped_value : flipped.value = -M.value := by
    simp only [CHSH.ContractionModel.value_eq_correlators, flipped_correlator]
    ring
  rw [← flipped_value]
  exact flipped.value_le_two_mul_sqrt_two

/-- The absolute CHSH value of a finite-dimensional quantum behavior is at most 2√2. -/
theorem chsh_abs_le_two_mul_sqrt_two (p : CHSHBehavior)
    (hp : IsQuantum p) : |CHSH.value p| ≤ 2 * Real.sqrt 2 := by
  obtain ⟨R, hProb⟩ := hp
  have same : CHSH.value p = R.chshValue := by
    simp only [CHSH.value, CHSH.tableValue, CHSH.tableCorrelator, Behavior.realTable,
      QuantumRealization.chshValue, QuantumRealization.chshCorrelator, hProb]
  rw [same]
  refine abs_le.mpr ⟨neg_le.mp ?_, R.chshValue_le_two_mul_sqrt_two⟩
  rw [R.chshValue_eq_toContractionModel_value]
  exact @contraction_neg_value_le_two_mul_sqrt_two R.HA R.HB
    R.fintypeHA R.decidableEqHA R.fintypeHB R.decidableEqHB R.toContractionModel

/-- The Popescu–Rohrlich box is no-signaling and has no finite quantum realization. -/
theorem pr_box_no_signaling_not_quantum : IsNoSignaling CHSH.prBox ∧ ¬ IsQuantum CHSH.prBox := by
  refine ⟨CHSH.prBox_isNoSignaling, ?_⟩
  intro hQuantum
  have hBound := chsh_abs_le_two_mul_sqrt_two CHSH.prBox hQuantum
  rw [CHSH.value_prBox, abs_of_nonneg (by norm_num)] at hBound
  have hSqrt : Real.sqrt 2 < 2 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

namespace Singlet

open QIT QIT.Bell QIT.TwoQubit
open scoped ComplexOrder Kronecker

private theorem half_add_pos (A : CMatrix Bool) (hHerm : A.IsHermitian)
    (hSquare : A * A = 1) : ((1 / 2 : ℂ) • (1 + A)).PosSemidef := by
  let P : CMatrix Bool := (1 / 2 : ℂ) • (1 + A)
  have hProjection : Matrix.conjTranspose P * P = P := by
    dsimp only [P]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hHerm.eq]
    simp only [star_div₀, star_one, star_ofNat, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      add_mul, mul_add, one_mul, mul_one, hSquare]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  change P.PosSemidef
  rw [← hProjection]
  exact Matrix.posSemidef_conjTranspose_mul_self P

private noncomputable def spectralPOVM (A : CMatrix Bool) (hHerm : A.IsHermitian)
    (hSquare : A * A = 1) : POVM Bool Bool where
  effects
    | false => (1 / 2 : ℂ) • (1 + A)
    | true => (1 / 2 : ℂ) • (1 - A)
  pos b := by
    cases b
    · exact half_add_pos A hHerm hSquare
    · simpa only [← sub_eq_add_neg] using
        half_add_pos (-A) hHerm.neg (by simpa only [neg_mul, mul_neg, neg_neg] using hSquare)
  sum_eq_one := by
    rw [Fintype.sum_bool]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

private theorem spectralPOVM_binaryObservable (A : CMatrix Bool) (hHerm : A.IsHermitian)
    (hSquare : A * A = 1) : (spectralPOVM A hHerm hSquare).binaryObservable = A := by
  ext i j
  simp only [POVM.binaryObservable, spectralPOVM,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private def aliceAxis (x : Fin 2) : CMatrix Bool := if x = 0 then sigmaZ else sigmaX

private noncomputable def bobAxis (y : Fin 2) : CMatrix Bool :=
  -(invSqrtTwo • (if y = 0 then sigmaZ + sigmaX else sigmaZ - sigmaX))

private theorem aliceAxis_hermitian (x : Fin 2) : (aliceAxis x).IsHermitian := by
  by_cases hx : x = 0 <;> simp [aliceAxis, hx, sigmaZ_isHermitian, sigmaX_isHermitian]

private theorem aliceAxis_square (x : Fin 2) : aliceAxis x * aliceAxis x = 1 := by
  by_cases hx : x = 0 <;> simp [aliceAxis, hx, sigmaZ_mul_self, sigmaX_mul_self]

private noncomputable def aliceMeasurement (x : Fin 2) : POVM Bool Bool :=
  spectralPOVM (aliceAxis x) (aliceAxis_hermitian x) (aliceAxis_square x)

private theorem pauli_anticommute : sigmaZ * sigmaX = -(sigmaX * sigmaZ) := by
  ext i j
  cases i <;> cases j <;> norm_num [sigmaZ, sigmaX, Matrix.mul_apply]

private theorem bobAxis_hermitian (y : Fin 2) : (bobAxis y).IsHermitian := by
  have hScalar : IsSelfAdjoint invSqrtTwo := star_invSqrtTwo
  by_cases hy : y = 0
  · simpa only [bobAxis, hy, ite_true] using
      ((sigmaZ_isHermitian.add sigmaX_isHermitian).smul hScalar).neg
  · simpa only [bobAxis, hy, ite_false] using
      ((sigmaZ_isHermitian.sub sigmaX_isHermitian).smul hScalar).neg

private theorem bobAxis_square (y : Fin 2) : bobAxis y * bobAxis y = 1 := by
  by_cases hy : y = 0 <;>
    simp only [bobAxis, hy, ite_true, ite_false, neg_mul, mul_neg,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      add_mul, mul_add, sub_mul, mul_sub, sigmaZ_mul_self, sigmaX_mul_self, pauli_anticommute]
  all_goals
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    calc
      _ = (invSqrtTwo * invSqrtTwo) * ((1 : CMatrix Bool) i j * 2) := by ring
      _ = _ := by rw [invSqrtTwo_mul_self]; ring

private noncomputable def bobMeasurement (y : Fin 2) : POVM Bool Bool :=
  spectralPOVM (bobAxis y) (bobAxis_hermitian y) (bobAxis_square y)

private noncomputable def jointMeasurement (M N : POVM Bool Bool) :
    POVM (Bool × Bool) (Bool × Bool) where
  effects b := M.effects b.1 ⊗ₖ N.effects b.2
  pos b := (M.pos b.1).kronecker (N.pos b.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← Matrix.kronecker_add, ← Matrix.add_kronecker]
    rw [add_comm (M.effects true), add_comm (N.effects true), M.binary_sum_effects,
      N.binary_sum_effects, Matrix.one_kronecker_one]

/-- The two-qubit realization using the singlet and the CHSH-optimal local measurements. -/
@[reducible] noncomputable def realization : QuantumRealization (Fin 2) (Fin 2) Bool Bool where
  HA := Bool
  HB := Bool
  rho := singletState
  alice := aliceMeasurement
  bob := bobMeasurement
  joint x y := jointMeasurement (aliceMeasurement x) (bobMeasurement y)
  joint_effects _ _ _ := rfl

/-- Alice measures the Pauli `Z` and `X` observables. -/
theorem alice_eq (x : Fin 2) : (realization.alice x).binaryObservable =
    (if x = 0 then sigmaZ else sigmaX) :=
  spectralPOVM_binaryObservable (aliceAxis x) (aliceAxis_hermitian x) (aliceAxis_square x)

/-- Bob measures the negative normalized sum and difference of `Z` and `X`. -/
theorem bob_eq (y : Fin 2) : (realization.bob y).binaryObservable =
    -(invSqrtTwo • (if y = 0 then sigmaZ + sigmaX else sigmaZ - sigmaX)) :=
  spectralPOVM_binaryObservable (bobAxis y) (bobAxis_hermitian y) (bobAxis_square y)

/-- The four singlet correlators for the specified Pauli measurement directions. -/
theorem correlator_eq (x y : Fin 2) :
    ((singletState.matrix * Matrix.kronecker (if x = 0 then sigmaZ else sigmaX)
      (-(invSqrtTwo • (if y = 0 then sigmaZ + sigmaX else sigmaZ - sigmaX)))).trace).re =
      (if x = 1 ∧ y = 1 then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2) := by
  have hSq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hCube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hSq]
  fin_cases x <;> fin_cases y <;>
    norm_num [Fintype.sum_prod_type, singletState, singletPureVector, rankOneMatrix,
      singletAmp, sigmaZ, sigmaX, Matrix.vecMulVec_apply, Matrix.kronecker, Matrix.mul_apply,
      Matrix.trace, invSqrtTwo] <;>
    ring_nf <;> rw [hCube] <;> ring

end Singlet

/-- QI-11.4. The singlet and the four local measurement directions above
attain the positive endpoint of the finite-dimensional Tsirelson bound. -/
theorem tsirelson_attained :
    ∃ p : CHSHBehavior, IsQuantum p ∧ CHSH.value p = 2 * Real.sqrt 2 := by
  let p : CHSHBehavior := {
    prob := Singlet.realization.prob
    prob_mem_stdSimplex := fun x y =>
      ⟨fun _ => zero_le, (Singlet.realization.joint x y).sum_prob Singlet.realization.rho⟩ }
  refine ⟨p, ⟨Singlet.realization, fun _ _ _ _ => rfl⟩, ?_⟩
  have h (x y : Fin 2) : Singlet.realization.chshCorrelator x y =
      if x = 1 ∧ y = 1 then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2 := by
    rw [QuantumRealization.chshCorrelator_eq_toContractionModel_correlator]
    change ((QIT.TwoQubit.singletState.matrix * Matrix.kronecker
      (Singlet.realization.alice x).binaryObservable
      (Singlet.realization.bob y).binaryObservable).trace).re = _
    rw [Singlet.alice_eq, Singlet.bob_eq]
    exact Singlet.correlator_eq x y
  change Singlet.realization.chshValue = 2 * Real.sqrt 2
  norm_num [QuantumRealization.chshValue, h]
  ring

end Coelestis.QuantumInformation
