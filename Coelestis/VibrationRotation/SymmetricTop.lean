import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# VR-06 · Symmetric-top energy levels (proof)

Proofs of the statements in `CoelestisStatements/VibrationRotation/SymmetricTop.lean`, under the
same names. Catalogue id VR-06.

**Theory.** A rigid symmetric top has two equal principal moments of inertia `I_B = I_C` and a
distinct one `I_A` about the figure axis. With `ħ = 1` its Hamiltonian is
`H = (J² − J_z²)/(2 I_B) + J_z²/(2 I_A) = B J² + (A − B) J_z²`, with rotational constants
`A = 1/(2 I_A)` and `B = 1/(2 I_B)`, and `J_z` the projection on the body-fixed figure axis.
Its levels are `E(J,K) = B J(J+1) + (A − B) K²` (Kronig and Rabi 1927).

**Setting.** A fixed integer `J ∈ ℕ` and the `(2J+1)`-dimensional real body-fixed space
`Fin (2J+1) → ℝ` with basis `|J,K⟩ = Pi.single i 1`, `K = i − J ∈ {−J, …, J}` (`symTopK`).
The operators are explicit: `J_z |K⟩ = K |K⟩`, the Condon–Shortley ladder operators
`J₊ |K⟩ = √(J(J+1) − K(K+1)) |K+1⟩` and its transpose `J₋`, and
`J² = J_z² + ½ (J₊J₋ + J₋J₊)`. The Casimir identity `J² = J(J+1)` on this space is proved,
not assumed. The moments of inertia enter only through `symTopRotConst I = 1/(2I)`; positivity of
`I_A`, `I_B` is physically required but not needed by the algebra, so no hypothesis is imposed.
Half-integer `J` is not treated.

**Results.** `symTopJsq_eq` (Casimir); `symTopHamiltonian_eq` (`H = B J² + (A − B) J_z²`);
`symTopHamiltonian_single` (each `|J,K⟩` is an eigenvector with eigenvalue `E(J,K)`);
`symTopEnergy_neg` (`E(J,K) = E(J,−K)`); `symTop_doubly_degenerate` (for `K ≠ 0`, `|J,−K⟩` is a
different basis vector with the same eigenvalue, so the level is doubly degenerate within the
body-fixed space); `symTop_prolate_iff` and `symTop_oblate_iff` (for `J ≥ 1`, `E(J,K)` increases
strictly with `|K|` exactly when `A > B`, prolate top, and decreases strictly with `|K|` exactly
when `A < B`, oblate top).

The full rotational space is the tensor product of this body-fixed space with the
`(2J+1)`-dimensional space-fixed `M` space, on which `H` acts trivially; every level therefore
carries an extra `(2J+1)`-fold `M`-degeneracy. That statement is only recorded here, not
formalized.

**Not covered here.** Asymmetric tops, centrifugal distortion, nuclear-spin statistics, the
space-fixed `M` quantum number, half-integer `J`, and the derivation of `H` from the classical
rigid body or Wigner `D`-functions.

**Proof sketch.** All operators act pointwise in the `|K⟩` basis. `J₊J₋` and `J₋J₊` are diagonal
with entries `c(K−1)² = J(J+1) − K(K−1)` and `c(K)² = J(J+1) − K(K+1)` (the radicands are
nonnegative for `−J ≤ K ≤ J`; at the ends `K = ∓J` the missing neighbour matches a zero
coefficient). Adding `K²` to half their sum gives `J(J+1)`. Then `H = B J(J+1) + (A − B) J_z²`
is diagonal with entry `E(J,K)`. `Fin.rev` sends `K` to `−K` and is a different index exactly when
`K ≠ 0`. For the orderings, `|K| < |K'|` gives `K² < K'²`, so `E(J,K') − E(J,K)` has the sign of
`A − B`; conversely compare `K = 0` with `K = 1`, which exists for `J ≥ 1`.
-/

namespace Coelestis.VibrationRotation

open Module

/-- Projection `K = i − J` of the basis index `i : Fin (2J + 1)`, so `K` runs over `−J, …, J`. -/
def symTopK (J : ℕ) (i : Fin (2 * J + 1)) : ℤ := (i : ℤ) - J

/-- Ladder coefficient `√(J(J+1) − K(K+1)) = ⟨K+1| J₊ |K⟩` (Condon–Shortley phase). -/
noncomputable def symTopLadder (J : ℕ) (K : ℤ) : ℝ :=
  Real.sqrt ((J : ℝ) * (J + 1) - (K : ℝ) * (K + 1))

/-- Body-fixed projection `J_z |J,K⟩ = K |J,K⟩`. -/
noncomputable def symTopJz (J : ℕ) : End ℝ (Fin (2 * J + 1) → ℝ) where
  toFun v i := (symTopK J i : ℝ) * v i
  map_add' _ _ := by funext i; simp [mul_add]
  map_smul' _ _ := by funext i; simp; ring

/-- Raising operator `J₊ |J,K⟩ = √(J(J+1) − K(K+1)) |J,K+1⟩`. -/
noncomputable def symTopJplus (J : ℕ) : End ℝ (Fin (2 * J + 1) → ℝ) where
  toFun v i :=
    if h : 0 < (i : ℕ) then symTopLadder J (symTopK J i - 1) * v ⟨i - 1, by omega⟩ else 0
  map_add' _ _ := by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Lowering operator `J₋ |J,K⟩ = √(J(J+1) − K(K−1)) |J,K−1⟩`, the transpose of `J₊`. -/
noncomputable def symTopJminus (J : ℕ) : End ℝ (Fin (2 * J + 1) → ℝ) where
  toFun v i :=
    if h : (i : ℕ) < 2 * J then symTopLadder J (symTopK J i) * v ⟨i + 1, by omega⟩ else 0
  map_add' _ _ := by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Total angular momentum squared `J² = J_z² + ½ (J₊J₋ + J₋J₊)`. -/
noncomputable def symTopJsq (J : ℕ) : End ℝ (Fin (2 * J + 1) → ℝ) :=
  symTopJz J * symTopJz J +
    (1 / 2 : ℝ) • (symTopJplus J * symTopJminus J + symTopJminus J * symTopJplus J)

/-- Rotational constant `1 / (2I)` of a principal moment of inertia `I` (units with `ħ = 1`). -/
noncomputable def symTopRotConst (I : ℝ) : ℝ := 1 / (2 * I)

/-- Symmetric-top Hamiltonian `H = (J² − J_z²) / (2 I_B) + J_z² / (2 I_A)`. -/
noncomputable def symTopHamiltonian (IA IB : ℝ) (J : ℕ) : End ℝ (Fin (2 * J + 1) → ℝ) :=
  symTopRotConst IB • (symTopJsq J - symTopJz J * symTopJz J) +
    symTopRotConst IA • (symTopJz J * symTopJz J)

/-- Symmetric-top term value `E(J,K) = B J(J+1) + (A − B) K²`. -/
noncomputable def symTopEnergy (A B : ℝ) (J : ℕ) (K : ℤ) : ℝ :=
  B * ((J : ℝ) * (J + 1)) + (A - B) * (K : ℝ) ^ 2

private lemma symTopLadder_sq (J : ℕ) (K : ℤ) (hlo : -(J : ℤ) - 1 ≤ K) (hhi : K ≤ J) :
    symTopLadder J K * symTopLadder J K = (J : ℝ) * (J + 1) - (K : ℝ) * (K + 1) := by
  have hlo' : -(J : ℝ) - 1 ≤ K := by exact_mod_cast hlo
  have hhi' : (K : ℝ) ≤ J := by exact_mod_cast hhi
  unfold symTopLadder
  rw [Real.mul_self_sqrt]
  nlinarith [mul_nonneg (sub_nonneg.2 hhi') (show (0 : ℝ) ≤ J + K + 1 by linarith)]

private lemma symTopJz_apply (J : ℕ) (v : Fin (2 * J + 1) → ℝ) (i : Fin (2 * J + 1)) :
    symTopJz J v i = (symTopK J i : ℝ) * v i := rfl

private lemma symTopJplus_Jminus_apply (J : ℕ) (v : Fin (2 * J + 1) → ℝ)
    (i : Fin (2 * J + 1)) :
    (symTopJplus J * symTopJminus J) v i =
      ((J : ℝ) * (J + 1) - (symTopK J i : ℝ) * (symTopK J i - 1)) * v i := by
  show (if h : 0 < (i : ℕ) then
    symTopLadder J (symTopK J i - 1) * symTopJminus J v ⟨i - 1, by omega⟩ else 0) = _
  have hi := i.isLt
  split_ifs with h
  · show symTopLadder J (symTopK J i - 1) * (if h' : ((i : ℕ) - 1) < 2 * J then
      symTopLadder J (symTopK J ⟨i - 1, by omega⟩) * v ⟨i - 1 + 1, by omega⟩ else 0) = _
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    have hk : symTopK J ⟨i - 1, by omega⟩ = symTopK J i - 1 := by
      simp only [symTopK]; push_cast [Nat.cast_sub (show 1 ≤ (i : ℕ) by omega)]; ring
    have hv : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin (2 * J + 1)) = i := by ext; simp; omega
    rw [hk, hv, ← mul_assoc, symTopLadder_sq J _ (by simp only [symTopK]; omega)
      (by simp only [symTopK]; omega)]
    push_cast; ring
  · have hi0 : (i : ℕ) = 0 := by omega
    simp only [symTopK, hi0]; push_cast; ring

private lemma symTopJminus_Jplus_apply (J : ℕ) (v : Fin (2 * J + 1) → ℝ)
    (i : Fin (2 * J + 1)) :
    (symTopJminus J * symTopJplus J) v i =
      ((J : ℝ) * (J + 1) - (symTopK J i : ℝ) * (symTopK J i + 1)) * v i := by
  show (if h : (i : ℕ) < 2 * J then
    symTopLadder J (symTopK J i) * symTopJplus J v ⟨i + 1, by omega⟩ else 0) = _
  have hi := i.isLt
  split_ifs with h
  · show symTopLadder J (symTopK J i) * (if h' : 0 < (i : ℕ) + 1 then
      symTopLadder J (symTopK J ⟨i + 1, by omega⟩ - 1) * v ⟨i + 1 - 1, by omega⟩ else 0) = _
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    have hk : symTopK J ⟨i + 1, by omega⟩ - 1 = symTopK J i := by
      simp only [symTopK]; push_cast; ring
    have hv : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin (2 * J + 1)) = i := by ext; simp
    rw [hk, hv, ← mul_assoc, symTopLadder_sq J _ (by simp only [symTopK]; omega)
      (by simp only [symTopK]; omega)]
  · have hi0 : (i : ℕ) = 2 * J := by omega
    simp only [symTopK, hi0]; push_cast; ring

/-- **Casimir.** On the spin-`J` representation `J² = J(J+1)`. -/
theorem symTopJsq_eq (J : ℕ) : symTopJsq J = ((J : ℝ) * (J + 1)) • 1 := by
  apply LinearMap.ext; intro v; funext i
  simp only [symTopJsq, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, one_apply_eq_self]
  rw [mul_apply_eq_comp, symTopJz_apply, symTopJz_apply, symTopJplus_Jminus_apply,
    symTopJminus_Jplus_apply]
  ring

/-- `H = B J² + (A − B) J_z²` with `A = 1/(2I_A)`, `B = 1/(2I_B)`. -/
theorem symTopHamiltonian_eq (IA IB : ℝ) (J : ℕ) :
    symTopHamiltonian IA IB J = symTopRotConst IB • symTopJsq J +
      (symTopRotConst IA - symTopRotConst IB) • (symTopJz J * symTopJz J) := by
  simp only [symTopHamiltonian]; module

/-- **Symmetric-top levels.** Each `|J,K⟩` is an eigenvector of `H` with eigenvalue
`E(J,K) = B J(J+1) + (A − B) K²`. -/
theorem symTopHamiltonian_single (IA IB : ℝ) (J : ℕ) (i : Fin (2 * J + 1)) :
    symTopHamiltonian IA IB J (Pi.single i 1) =
      symTopEnergy (symTopRotConst IA) (symTopRotConst IB) J (symTopK J i) • Pi.single i 1 := by
  rw [symTopHamiltonian_eq, symTopJsq_eq]
  funext j
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_apply_eq_comp, symTopJz_apply, symTopEnergy]
  by_cases hj : j = i
  · subst hj; simp only [Pi.single_eq_same]; ring
  · simp [hj]

/-- **K-degeneracy.** `E(J,K) = E(J,−K)`. -/
theorem symTopEnergy_neg (A B : ℝ) (J : ℕ) (K : ℤ) :
    symTopEnergy A B J (-K) = symTopEnergy A B J K := by
  simp [symTopEnergy]

/-- **Double degeneracy for `K ≠ 0`.** The mirror state `|J,−K⟩` is a different basis vector
with the same eigenvalue. -/
theorem symTop_doubly_degenerate (IA IB : ℝ) (J : ℕ) (i : Fin (2 * J + 1))
    (hK : symTopK J i ≠ 0) :
    symTopK J i.rev = -symTopK J i ∧ i.rev ≠ i ∧
      symTopHamiltonian IA IB J (Pi.single i.rev 1) =
        symTopEnergy (symTopRotConst IA) (symTopRotConst IB) J (symTopK J i) •
          Pi.single i.rev 1 := by
  have hrev : symTopK J i.rev = -symTopK J i := by
    simp only [symTopK, Fin.val_rev]
    have := i.isLt
    omega
  refine ⟨hrev, fun h => hK ?_, ?_⟩
  · have := congrArg (symTopK J) h; rw [hrev] at this; omega
  · rw [symTopHamiltonian_single, hrev, symTopEnergy_neg]

/-- **Prolate ordering.** For `J ≥ 1`, within the body-fixed space `E(J,K)` increases strictly
with `|K|` exactly when `A > B`. -/
theorem symTop_prolate_iff (A B : ℝ) (J : ℕ) (hJ : 1 ≤ J) :
    (∀ i j : Fin (2 * J + 1), |symTopK J i| < |symTopK J j| →
      symTopEnergy A B J (symTopK J i) < symTopEnergy A B J (symTopK J j)) ↔ B < A := by
  constructor
  · intro hmono
    have h := hmono ⟨J, by omega⟩ ⟨J + 1, by omega⟩ (by simp [symTopK])
    simp [symTopEnergy, symTopK] at h
    linarith
  · intro hBA i j hij
    have hsq : (symTopK J i : ℝ) ^ 2 < (symTopK J j : ℝ) ^ 2 := by
      rw [sq_lt_sq, ← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hij
    simp only [symTopEnergy]
    nlinarith [mul_lt_mul_of_pos_left hsq (sub_pos.2 hBA)]

/-- **Oblate ordering.** For `J ≥ 1`, within the body-fixed space `E(J,K)` decreases strictly
with `|K|` exactly when `A < B`. -/
theorem symTop_oblate_iff (A B : ℝ) (J : ℕ) (hJ : 1 ≤ J) :
    (∀ i j : Fin (2 * J + 1), |symTopK J i| < |symTopK J j| →
      symTopEnergy A B J (symTopK J j) < symTopEnergy A B J (symTopK J i)) ↔ A < B := by
  constructor
  · intro hmono
    have h := hmono ⟨J, by omega⟩ ⟨J + 1, by omega⟩ (by simp [symTopK])
    simp [symTopEnergy, symTopK] at h
    linarith
  · intro hAB i j hij
    have hsq : (symTopK J i : ℝ) ^ 2 < (symTopK J j : ℝ) ^ 2 := by
      rw [sq_lt_sq, ← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hij
    simp only [symTopEnergy]
    nlinarith [mul_lt_mul_of_pos_left hsq (sub_pos.2 hAB)]

end Coelestis.VibrationRotation
