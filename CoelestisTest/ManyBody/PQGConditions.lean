import Coelestis.ManyBody.PQGConditions
import QM.ManyBody.ModeRotation

/-!
# Tests for MB-09 · P, Q, G positivity conditions for the 2-RDM

1. **The hypotheses can hold together** (the statements are not vacuous): the configuration
   `|{0}⟩` is normalized (MB-09.1–MB-09.3); the one-member ensemble of the two-electron
   configuration `|{0, 1}⟩` is a two-electron ensemble with `N ≥ 2` (MB-09.4, MB-09.5).
2. **Known answers** for the one-electron determinant `|{0}⟩` in three spin orbitals, where
   `γ = diag(1, 0, 0)` and `D = 0`:
   * particle–hole matrix: `G_{01,01} = ⟨c_0† c_1 c_1† c_0⟩ = 1` (electron in orbital 0, orbital 1
     empty), `G_{10,10} = 0` (orbital 1 empty);
   * two-hole matrix: `Q_{12,12} = ⟨c_1 c_2 c_2† c_1†⟩ = 1` (both orbitals empty),
     `Q_{12,21} = -1` (antisymmetry), `Q_{01,01} = 0` (orbital 0 occupied, so `c_0†` kills it).
   These values come from the affine formulas `qMat`, `gMat` and agree with the expectation values
   given by MB-09.2.
-/

namespace Coelestis.ManyBody.PQGTest

open Matrix QM.ManyBody
open scoped ComplexOrder

/-- The one-electron configuration `|{0}⟩` in three spin orbitals. -/
noncomputable def conf₀ : Fock 3 := EuclideanSpace.single ({0} : Finset (Fin 3)) 1

/-- The two-electron configuration `|{0, 1}⟩` in two spin orbitals. -/
noncomputable def conf₀₁ : Fock 2 := EuclideanSpace.single ({0, 1} : Finset (Fin 2)) 1

/-- Test 1a: `|{0}⟩` is normalized, so MB-09.1–MB-09.3 apply to it. -/
theorem conf₀_norm : ‖conf₀‖ = 1 := (isNState_single _).1

/-- Test 1b: the one-member ensemble of `|{0, 1}⟩` is a two-electron ensemble, so MB-09.4 and
MB-09.5 (which needs `N ≥ 2`) apply to it. -/
theorem conf₀₁_ens : IsNEnsemble 2 (fun _ : Unit => (1 : ℝ)) (fun _ => conf₀₁) := by
  refine ⟨fun _ => zero_le_one, by simp, fun _ => ?_⟩
  have h := isNState_single ({0, 1} : Finset (Fin 2))
  rwa [show ({0, 1} : Finset (Fin 2)).card = 2 by decide] at h

example : (rdm2Ens (fun _ : Unit => (1 : ℝ)) (fun _ => conf₀₁)).PosSemidef ∧
    (qMat ((((2 : ℕ) : ℂ) - 1)⁻¹ • Matrix.of fun i j =>
        ∑ k, rdm2Ens (fun _ : Unit => (1 : ℝ)) (fun _ => conf₀₁) (i, k) (j, k))
      (rdm2Ens (fun _ : Unit => (1 : ℝ)) (fun _ => conf₀₁))).PosSemidef :=
  let h := pqg_conditions_of_rdm2 le_rfl conf₀₁_ens
  ⟨h.2.1, h.2.2.1⟩

/-- `γ(|{0}⟩) = diag(1, 0, 0)`. -/
theorem rdm1_conf₀ : rdm1 conf₀ = diagonal ![1, 0, 0] := by
  rw [conf₀, rdm1_single]
  congr 1
  funext i
  fin_cases i <;> simp

/-- A one-electron state has `D = 0`: two annihilations empty it. -/
theorem rdm2_conf₀ : rdm2 conf₀ = 0 := by
  have hv : ∀ s : Finset (Fin 3), s.card ≠ 1 → conf₀ s = 0 := fun s hs =>
    isNState_apply_eq_zero (isNState_single ({0} : Finset (Fin 3))) (by simpa using hs)
  have h2 : ∀ a b : Fin 3, annOp b (annOp a conf₀) = 0 := by
    intro a b
    have h1 : ∀ s : Finset (Fin 3), s.card ≠ 0 → annOp a conf₀ s = 0 := fun s hs =>
      annOp_apply_eq_zero hv a (by omega)
    ext t
    rw [annOp_apply_eq_zero h1 b (by omega)]
    rfl
  ext p q
  rw [rdm2_eq_inner, h2, inner_zero_left]
  rfl

/-- Test 2a (known answer): `G_{01,01} = 1` and `G_{10,10} = 0` for `|{0}⟩`. -/
theorem gMat_conf₀ :
    gMat (rdm1 conf₀) (rdm2 conf₀) (0, 1) (0, 1) = 1 ∧
      gMat (rdm1 conf₀) (rdm2 conf₀) (1, 0) (1, 0) = 0 := by
  rw [rdm1_conf₀, rdm2_conf₀]
  simp [gMat, kd]

/-- Test 2b (known answer): `Q_{12,12} = 1`, `Q_{12,21} = -1` and `Q_{01,01} = 0` for `|{0}⟩`. -/
theorem qMat_conf₀ :
    qMat (rdm1 conf₀) (rdm2 conf₀) (1, 2) (1, 2) = 1 ∧
      qMat (rdm1 conf₀) (rdm2 conf₀) (1, 2) (2, 1) = -1 ∧
      qMat (rdm1 conf₀) (rdm2 conf₀) (0, 1) (0, 1) = 0 := by
  rw [rdm1_conf₀, rdm2_conf₀]
  simp [qMat, kd]

/-- Test 2c (through MB-09.2): `⟨c_1 c_2 c_2† c_1†⟩ = 1` and `⟨c_0† c_1 c_1† c_0⟩ = 1` in `|{0}⟩`. -/
example : inner ℂ conf₀ (annOp 1 (annOp 2 (creOp 2 (creOp 1 conf₀)))) = 1 ∧
    inner ℂ conf₀ (creOp 0 (annOp 1 (creOp 1 (annOp 0 conf₀)))) = 1 := by
  have hQ := (qMat_gMat_eq_expectation conf₀_norm (1, 2) (1, 2)).1
  have hG := (qMat_gMat_eq_expectation conf₀_norm (0, 1) (0, 1)).2
  exact ⟨hQ ▸ qMat_conf₀.1, hG ▸ gMat_conf₀.1⟩

/-- Two occupied orbitals give a nonzero pair density. -/
theorem rdm2_conf₀₁_0101 : rdm2 conf₀₁ (0, 1) (0, 1) = 1 := by
  have ha : annOp 0 conf₀₁ = EuclideanSpace.single ({1} : Finset (Fin 2)) 1 := by
    rw [annOp, conf₀₁, EuclideanSpace.single, PiLp.single, toEuclideanCLM_toLp, ann_mulVec_single]
    simp [jwSign, below, EuclideanSpace.single]
  have hb : annOp 1 (EuclideanSpace.single ({1} : Finset (Fin 2)) 1) =
      EuclideanSpace.single (∅ : Finset (Fin 2)) 1 := by
    rw [annOp, EuclideanSpace.single, PiLp.single, toEuclideanCLM_toLp, ann_mulVec_single]
    simp [jwSign, below, EuclideanSpace.single]
  rw [rdm2_eq_inner, ha, hb]
  simp

/-- Direct two-particle contraction at (0,0), independently of MB-09.5. -/
example : (∑ k : Fin 2, rdm2 conf₀₁ (0, k) (0, k)) = rdm1 conf₀₁ 0 0 := by
  have hz : rdm2 conf₀₁ (0, 0) (0, 0) = 0 := by
    have h := rdm2_swap_left conf₀₁ 0 0 (0, 0)
    linear_combination h / 2
  have hg : rdm1 conf₀₁ 0 0 = 1 := by
    rw [conf₀₁, rdm1_single]
    simp
  simp [Fin.sum_univ_two, hz, rdm2_conf₀₁_0101, hg]

end Coelestis.ManyBody.PQGTest
