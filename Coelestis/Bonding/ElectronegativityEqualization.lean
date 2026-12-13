import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# CB-09 · Electronegativity equalization in the quadratic charge model

**Theory.** Sanderson's principle of electronegativity equalization: when atoms combine, electron
density flows between them until every atom in the molecule has the same electronegativity. In the
quadratic (Parr–Pearson / electronegativity-equalization-method) model, the energy of atom `i`
carrying net charge `q_i` is, up to a constant,

  `E_i(q_i) = χ_i q_i + η_i q_i² / 2`,

with `χ_i` the atom's electronegativity and `η_i > 0` its hardness (curvature). The charges are
found by minimizing the total energy `E(q) = Σ_i E_i(q_i)` at fixed total charge `Σ_i q_i = Q`.

**Sign convention.** `q_i` is a net *charge* (positive when the atom loses electrons), so
`q_i = -ΔN_i`. Then `∂E_i/∂q_i = χ_i + η_i q_i = -∂E_i/∂N_i` is the electronegativity of atom `i`
in the molecule, i.e. *minus* its electronic chemical potential (CB-06). The common value `χ̄`
reached at the optimum (`eqElectronegativity`) is the equalized molecular electronegativity; the
molecular chemical potential is `-χ̄`. `χ̄` is also the Lagrange multiplier of the charge
constraint.

**Results.** For a nonempty finite set of atoms `ι`, real `χ, η : ι → ℝ` with every `η_i > 0`
and any total charge `Q`:
* `χ̄ = (Q + Σ_j χ_j/η_j) / (Σ_j 1/η_j)` and `q*_i = (χ̄ - χ_i)/η_i` (definitions);
* `eqCharge_sum`: `Σ_i q*_i = Q`;
* `hasDerivAt_atomEnergy`, `electronegativity_equalized`: `∂E_i/∂q_i` at `q*_i` equals `χ̄`
  for every atom (equalization);
* `eqCharge_unique_min`: `q*` lies on the constraint hyperplane and is its unique global energy
  minimizer: `E(q*) < E(q)` for every other `q` with `Σ q = Q` (strict convexity);
* `isMinOn_iff_equalized`: a point of the hyperplane is a constrained minimizer if and only if all
  atomic electronegativities `χ_i + η_i q_i` are equal (so every constrained minimizer equalizes);
* `twoAtom_charge`, `twoAtom_eqElectronegativity`: for a neutral diatomic,
  `q_A = (χ_B - χ_A)/(η_A + η_B)` and `χ̄ = (η_B χ_A + η_A χ_B)/(η_A + η_B)`.

**Proof sketch.** For any `p, q`,
`E(q) - E(p) = Σ (χ_i + η_i p_i)(q_i - p_i) + Σ η_i (q_i - p_i)²/2` (exact, the energy is
quadratic). If every `χ_i + η_i p_i` equals `λ` and `Σ q = Σ p`, the first sum is `λ · 0 = 0` and
the second is `≥ 0`, with equality only for `q = p` since `η_i > 0`.

**Not covered.** Where the quadratic model comes from (truncated Taylor expansion of `E(N)`,
finite-difference values `χ = (I + A)/2`, `η = I - A`: CB-05, CB-06, CB-07); interatomic
Coulomb terms `Σ_{i<j} q_i q_j J_ij` of the full EEM/QEq models (their matrix version is not
stated here); Sanderson's geometric-mean rule; bounds keeping the charges physical.

Catalogue id CB-09 (propositions CB-09.1 to CB-09.7).
-/

namespace Coelestis.Bonding

open Finset

/-- Energy of one atom with electronegativity `χ` and hardness `η` carrying net charge `q`
(relative to the neutral atom): `χ q + η q² / 2`. -/
noncomputable def atomEnergy (χ η q : ℝ) : ℝ := χ * q + η * q ^ 2 / 2

/-- Total energy `Σ_i E_i(q_i)` of a set of atoms with charges `q`. -/
noncomputable def totalEnergy {ι : Type*} [Fintype ι] (χ η q : ι → ℝ) : ℝ :=
  ∑ i, atomEnergy (χ i) (η i) (q i)

/-- The equalized electronegativity `χ̄ = (Q + Σ_j χ_j/η_j) / (Σ_j 1/η_j)` at total charge `Q`
(minus the molecular chemical potential; the Lagrange multiplier of `Σ q = Q`). -/
noncomputable def eqElectronegativity {ι : Type*} [Fintype ι] (χ η : ι → ℝ) (Q : ℝ) : ℝ :=
  (Q + ∑ j, χ j / η j) / ∑ j, 1 / η j

/-- The equalized charges `q*_i = (χ̄ - χ_i) / η_i`. -/
noncomputable def eqCharge {ι : Type*} [Fintype ι] (χ η : ι → ℝ) (Q : ℝ) (i : ι) : ℝ :=
  (eqElectronegativity χ η Q - χ i) / η i

/-- The exact quadratic expansion of the total energy around any charge vector `p`. -/
private lemma totalEnergy_sub {ι : Type*} [Fintype ι] (χ η p q : ι → ℝ) :
    totalEnergy χ η q - totalEnergy χ η p =
      ∑ i, (χ i + η i * p i) * (q i - p i) + ∑ i, η i * (q i - p i) ^ 2 / 2 := by
  unfold totalEnergy atomEnergy
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- If all atomic electronegativities at `p` equal `λ` and `Σ q = Σ p`, then
`E(q) - E(p) = Σ η_i (q_i - p_i)² / 2`. -/
private lemma totalEnergy_sub_of_equalized {ι : Type*} [Fintype ι] (χ η p q : ι → ℝ) (lam : ℝ)
    (hEq : ∀ i, χ i + η i * p i = lam) (hSum : ∑ i, q i = ∑ i, p i) :
    totalEnergy χ η q - totalEnergy χ η p = ∑ i, η i * (q i - p i) ^ 2 / 2 := by
  rw [totalEnergy_sub]
  simp only [hEq]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hSum, sub_self, mul_zero, zero_add]

private lemma sum_inv_pos {ι : Type*} [Fintype ι] [Nonempty ι] (η : ι → ℝ) (hη : ∀ i, 0 < η i) :
    0 < ∑ j, 1 / η j :=
  Finset.sum_pos (fun i _ => one_div_pos.mpr (hη i)) Finset.univ_nonempty

/-- **(CB-09.1) Charge conservation.** The equalized charges add up to the total charge `Q`. -/
theorem eqCharge_sum {ι : Type*} [Fintype ι] [Nonempty ι] (χ η : ι → ℝ) (hη : ∀ i, 0 < η i)
    (Q : ℝ) : ∑ i, eqCharge χ η Q i = Q := by
  have hS := sum_inv_pos η hη
  have hsplit : ∑ i, eqCharge χ η Q i =
      eqElectronegativity χ η Q * ∑ i, 1 / η i - ∑ i, χ i / η i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold eqCharge; ring
  rw [hsplit, eqElectronegativity, div_mul_cancel₀ _ hS.ne']
  ring

/-- **(CB-09.2) Atomic electronegativity as a derivative.** The derivative of the atomic
energy is `dE_i/dq_i = χ_i + η_i q_i`, the electronegativity of the atom at charge `q_i`. -/
theorem hasDerivAt_atomEnergy (χ η q : ℝ) :
    HasDerivAt (fun x => atomEnergy χ η x) (χ + η * q) q := by
  unfold atomEnergy
  have h : HasDerivAt (fun x => χ * x + η * x ^ 2 / 2)
      (χ * 1 + η * ((2 : ℕ) * q ^ (2 - 1)) / 2) q :=
    HasDerivAt.add ((hasDerivAt_id' q).const_mul χ) (((hasDerivAt_pow 2 q).const_mul η).div_const 2)
  exact h.congr_deriv (by norm_num; ring)

/-- **(CB-09.3) Electronegativity equalization.** At the equalized charges every atom has the
same electronegativity `dE_i/dq_i (q*_i) = χ_i + η_i q*_i = χ̄`. -/
theorem electronegativity_equalized {ι : Type*} [Fintype ι] (χ η : ι → ℝ) (hη : ∀ i, 0 < η i)
    (Q : ℝ) (i : ι) :
    χ i + η i * eqCharge χ η Q i = eqElectronegativity χ η Q ∧
      HasDerivAt (fun x => atomEnergy (χ i) (η i) x) (eqElectronegativity χ η Q)
        (eqCharge χ η Q i) := by
  have h : χ i + η i * eqCharge χ η Q i = eqElectronegativity χ η Q := by
    unfold eqCharge
    rw [mul_div_cancel₀ _ (hη i).ne']
    ring
  exact ⟨h, h ▸ hasDerivAt_atomEnergy _ _ _⟩

/-- **(CB-09.4) Unique constrained minimum.** The equalized charges satisfy `Σ q* = Q` and
strictly minimize the total energy among all charge vectors with total charge `Q`. -/
theorem eqCharge_unique_min {ι : Type*} [Fintype ι] [Nonempty ι] (χ η : ι → ℝ)
    (hη : ∀ i, 0 < η i) (Q : ℝ) :
    ∑ i, eqCharge χ η Q i = Q ∧
      ∀ q : ι → ℝ, ∑ i, q i = Q → q ≠ eqCharge χ η Q →
        totalEnergy χ η (eqCharge χ η Q) < totalEnergy χ η q := by
  refine ⟨eqCharge_sum χ η hη Q, fun q hq hne => ?_⟩
  have hdiff := totalEnergy_sub_of_equalized χ η (eqCharge χ η Q) q (eqElectronegativity χ η Q)
    (fun i => (electronegativity_equalized χ η hη Q i).1) (by rw [hq, eqCharge_sum χ η hη Q])
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∑ i, η i * (q i - eqCharge χ η Q i) ^ 2 / 2 := by
    refine Finset.sum_pos' (fun i _ => by have := hη i; positivity) ⟨j, Finset.mem_univ _, ?_⟩
    have := hη j
    have : 0 < (q j - eqCharge χ η Q j) ^ 2 := by
      have : q j - eqCharge χ η Q j ≠ 0 := sub_ne_zero.mpr hj
      positivity
    positivity
  linarith

/-- **(CB-09.5) Minimizers are exactly the equalized points.** A charge vector with total charge
`Q` minimizes the total energy on the hyperplane `Σ q = Q` if and only if all atomic
electronegativities `χ_i + η_i q_i` are equal. In particular every constrained minimizer
equalizes the electronegativities. -/
theorem isMinOn_iff_equalized {ι : Type*} [Fintype ι] [Nonempty ι] (χ η : ι → ℝ)
    (hη : ∀ i, 0 < η i) (Q : ℝ) (q : ι → ℝ) (hq : ∑ i, q i = Q) :
    IsMinOn (totalEnergy χ η) {p | ∑ i, p i = Q} q ↔ ∃ lam : ℝ, ∀ i, χ i + η i * q i = lam := by
  constructor
  · intro hmin
    have hle : totalEnergy χ η q ≤ totalEnergy χ η (eqCharge χ η Q) :=
      hmin (show ∑ i, eqCharge χ η Q i = Q from eqCharge_sum χ η hη Q)
    have hEqq : q = eqCharge χ η Q := by
      by_contra hne
      have := (eqCharge_unique_min χ η hη Q).2 q hq hne
      linarith
    exact ⟨eqElectronegativity χ η Q, fun i => hEqq ▸ (electronegativity_equalized χ η hη Q i).1⟩
  · rintro ⟨lam, hlam⟩ p (hp : ∑ i, p i = Q)
    have hdiff := totalEnergy_sub_of_equalized χ η q p lam hlam (by rw [hp, hq])
    have : 0 ≤ ∑ i, η i * (p i - q i) ^ 2 / 2 :=
      Finset.sum_nonneg fun i _ => by have := hη i; positivity
    show totalEnergy χ η q ≤ totalEnergy χ η p
    linarith

/-- **(CB-09.6) Neutral diatomic: charge transfer.** For two atoms `A = 0`, `B = 1` with total
charge `0`, atom `A` carries `q_A = (χ_B - χ_A)/(η_A + η_B)` (positive when `B` is the more
electronegative atom) and `q_B = -q_A`. -/
theorem twoAtom_charge (χ η : Fin 2 → ℝ) (hη : ∀ i, 0 < η i) :
    eqCharge χ η 0 0 = (χ 1 - χ 0) / (η 0 + η 1) ∧ eqCharge χ η 0 1 = -eqCharge χ η 0 0 := by
  have h0 := hη 0
  have h1 := hη 1
  have hs := eqCharge_sum χ η hη 0
  rw [Fin.sum_univ_two] at hs
  refine ⟨?_, by linarith⟩
  unfold eqCharge eqElectronegativity
  simp only [Fin.sum_univ_two]
  field_simp
  ring

/-- **(CB-09.7) Neutral diatomic: equalized electronegativity.** It is the hardness-weighted
mean `χ̄ = (η_B χ_A + η_A χ_B)/(η_A + η_B)`. -/
theorem twoAtom_eqElectronegativity (χ η : Fin 2 → ℝ) (hη : ∀ i, 0 < η i) :
    eqElectronegativity χ η 0 = (η 1 * χ 0 + η 0 * χ 1) / (η 0 + η 1) := by
  have h0 := hη 0
  have h1 := hη 1
  unfold eqElectronegativity
  simp only [Fin.sum_univ_two]
  field_simp
  ring

end Coelestis.Bonding
