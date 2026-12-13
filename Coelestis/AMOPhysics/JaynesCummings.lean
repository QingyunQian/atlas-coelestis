import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# AM-11 · Jaynes–Cummings model: dressed states and vacuum Rabi oscillations (proof)

Proofs of the statements in `CoelestisStatements/AMOPhysics/JaynesCummings.lean`, under the same
names. Catalogue id AM-11.

**Proof sketch.**
* *Spectrum.* For the 2×2 block `[[a, b], [b, d]]` the determinant `det (E • 1 − H)` is
  `(E − a)(E − d) − b²`. With `a + d = (2n + 1) ω_c`, `a − d = Δ` and `b² = g² (n + 1)` this
  factors as `(E − E₊)(E − E₋)`, using `√x² = x` for `x ≥ 0`. A real `E` is an eigenvalue exactly
  when this determinant vanishes (`Matrix.exists_mulVec_eq_zero_iff`).
* *Dynamics.* On resonance, `ψ(t) = e^{−i m t} (cos Ω t, −i sin Ω t)` with `m = (n + ½) ω` and
  `Ω = g √(n + 1)` solves `ψ' = −i H ψ` with `ψ(0) = (1, 0)`, checked componentwise by the product
  and chain rules. The right-hand side is linear, hence Lipschitz, so the solution is unique
  (`ODE_solution_unique_univ`). Since `|e^{−i m t}| = 1` the populations are `cos² Ω t` and
  `sin² Ω t`.
-/

namespace Coelestis.AMOPhysics

open Matrix Complex

/-- The Jaynes–Cummings Hamiltonian (ħ = 1) restricted to the invariant block spanned by
`|e, n⟩` (index `0`) and `|g, n + 1⟩` (index `1`), for cavity frequency `ωc`, atomic frequency `ωa`
and vacuum coupling `g`: diagonal energies `n ω_c + ω_a / 2` and `(n + 1) ω_c − ω_a / 2`,
off-diagonal coupling `g √(n + 1)`. -/
noncomputable def jcBlock (ωc ωa g : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![n * ωc + ωa / 2, g * Real.sqrt (n + 1); g * Real.sqrt (n + 1), (n + 1) * ωc - ωa / 2]

/-- The dressed energy `(n + ½) ω_c + s · ½ √(Δ² + 4 g² (n + 1))` with detuning
`Δ = ω_a − ω_c`; `s = 1` gives `E₊` and `s = −1` gives `E₋`. -/
noncomputable def dressedEnergy (ωc ωa g : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (n + 1 / 2) * ωc + s * (1 / 2) * Real.sqrt ((ωa - ωc) ^ 2 + 4 * g ^ 2 * (n + 1))

/-- **Characteristic polynomial.** The characteristic polynomial of the block, evaluated at `E`,
factors as `(E − E₊)(E − E₋)`. -/
theorem jcBlock_charpoly_eval (ωc ωa g : ℝ) (n : ℕ) (E : ℝ) :
    (jcBlock ωc ωa g n).charpoly.eval E =
      (E - dressedEnergy ωc ωa g n 1) * (E - dressedEnergy ωc ωa g n (-1)) := by
  rw [Matrix.eval_charpoly]
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hR : (0 : ℝ) ≤ (ωa - ωc) ^ 2 + 4 * g ^ 2 * (n + 1) := by positivity
  have hsq1 := Real.sq_sqrt hn
  have hsq2 := Real.sq_sqrt hR
  rw [show Matrix.scalar (Fin 2) E - jcBlock ωc ωa g n =
      !![E - (n * ωc + ωa / 2), -(g * Real.sqrt (n + 1));
        -(g * Real.sqrt (n + 1)), E - ((n + 1) * ωc - ωa / 2)] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jcBlock]]
  rw [Matrix.det_fin_two_of]
  simp only [dressedEnergy]
  linear_combination (-(g ^ 2)) * hsq1 + (1 / 4) * hsq2

private theorem det_sub_eq (ωc ωa g : ℝ) (n : ℕ) (E : ℝ) :
    (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - jcBlock ωc ωa g n).det =
      (E - dressedEnergy ωc ωa g n 1) * (E - dressedEnergy ωc ωa g n (-1)) := by
  rw [← jcBlock_charpoly_eval, Matrix.eval_charpoly]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]

private theorem mulVec_eq_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (E : ℝ) (v : Fin 2 → ℝ) :
    (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) *ᵥ v = 0 ↔ A *ᵥ v = E • v := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- **Dressed states.** For each sign `s = ±1` the dressed energy
`E_s = (n + ½) ω_c + s · ½ √(Δ² + 4 g² (n + 1))` is an eigenvalue of the block: it has a nonzero
eigenvector. -/
theorem jcBlock_hasEigenvector (ωc ωa g : ℝ) (n : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ jcBlock ωc ωa g n *ᵥ v = dressedEnergy ωc ωa g n s • v := by
  have hdet : (dressedEnergy ωc ωa g n s • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      jcBlock ωc ωa g n).det = 0 := by
    rw [det_sub_eq]
    rcases hs with rfl | rfl <;> simp
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact ⟨v, hv, (mulVec_eq_iff _ _ _).mp hker⟩

/-- **Completeness of the dressed spectrum.** Every eigenvalue of the block is one of the two
dressed energies `E₊` or `E₋`. -/
theorem jcBlock_eigenvalue_eq (ωc ωa g : ℝ) (n : ℕ) (E : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0)
    (hEig : jcBlock ωc ωa g n *ᵥ v = E • v) :
    E = dressedEnergy ωc ωa g n 1 ∨ E = dressedEnergy ωc ωa g n (-1) := by
  have hdet : (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - jcBlock ωc ωa g n).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, (mulVec_eq_iff _ _ _).mpr hEig⟩
  rw [det_sub_eq] at hdet
  rcases mul_eq_zero.mp hdet with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- The explicit resonant solution `e^{−i m t} (cos Ω t, −i sin Ω t)`. -/
private noncomputable def rabiSol (m Ω : ℝ) (t : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-(I * m * t)) * Complex.cos (Ω * t),
    -I * Complex.exp (-(I * m * t)) * Complex.sin (Ω * t)]

private theorem rabiSol_hasDerivAt (ω g : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (rabiSol ((n + 1 / 2) * ω) (g * Real.sqrt (n + 1)))
      (-I • ((jcBlock ω ω g n).map Complex.ofReal *ᵥ
        rabiSol ((n + 1 / 2) * ω) (g * Real.sqrt (n + 1)) t)) t := by
  set m : ℝ := (n + 1 / 2) * ω with hm
  set Ω : ℝ := g * Real.sqrt (n + 1) with hΩ
  have hE : HasDerivAt (fun y : ℂ => Complex.exp (-(I * m * y))) (-(I * m) *
      Complex.exp (-(I * m * t))) (t : ℂ) := by
    have h := ((hasDerivAt_id (t : ℂ)).const_mul (I * (m : ℂ))).neg.cexp
    convert h using 1 <;> simp [mul_comm]
  have hC : HasDerivAt (fun y : ℂ => Complex.cos (Ω * y)) (-Complex.sin (Ω * t) * Ω) (t : ℂ) := by
    have h := ((hasDerivAt_id (t : ℂ)).const_mul (Ω : ℂ)).ccos
    exact h.congr_deriv (by simp)
  have hS : HasDerivAt (fun y : ℂ => Complex.sin (Ω * y)) (Complex.cos (Ω * t) * Ω) (t : ℂ) := by
    have h := ((hasDerivAt_id (t : ℂ)).const_mul (Ω : ℂ)).csin
    exact h.congr_deriv (by simp)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have h : HasDerivAt (fun x : ℝ => rabiSol m Ω x 0) _ t := (hE.mul hC).comp_ofReal
    refine h.congr_deriv ?_
    simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two,
      map_apply, jcBlock, rabiSol, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, smul_eq_mul, hm, hΩ]
    push_cast
    ring_nf
    simp only [Complex.I_sq]; ring
  · have h : HasDerivAt (fun x : ℝ => rabiSol m Ω x 1) _ t :=
      ((hE.mul hS).const_mul (-I)).comp_ofReal |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [rabiSol, mul_assoc])
    refine h.congr_deriv ?_
    simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, mulVec, dotProduct, Fin.sum_univ_two,
      map_apply, jcBlock, rabiSol, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, smul_eq_mul, hm, hΩ]
    push_cast
    ring_nf

/-- **Resonant Rabi oscillation in the `n`-th block.** On resonance (`ω_a = ω_c`), every
solution of the Schrödinger equation `ψ' = −i H ψ` (ħ = 1) on the block that starts in `|e, n⟩`
has populations `|ψ_{e,n}(t)|² = cos²(g √(n + 1) t)` and `|ψ_{g,n+1}(t)|² = sin²(g √(n + 1) t)`. -/
theorem resonant_rabi (ωc ωa g : ℝ) (n : ℕ) (hRes : ωa = ωc) (ψ : ℝ → Fin 2 → ℂ)
    (hSchr : ∀ t, HasDerivAt ψ (-I • ((jcBlock ωc ωa g n).map Complex.ofReal *ᵥ ψ t)) t)
    (hInit : ψ 0 = ![1, 0]) (t : ℝ) :
    Complex.normSq (ψ t 0) = Real.cos (g * Real.sqrt (n + 1) * t) ^ 2 ∧
      Complex.normSq (ψ t 1) = Real.sin (g * Real.sqrt (n + 1) * t) ^ 2 := by
  subst hRes
  set H := (jcBlock ωa ωa g n).map Complex.ofReal
  set m : ℝ := (n + 1 / 2) * ωa with hm
  set Ω : ℝ := g * Real.sqrt (n + 1) with hΩ
  have hLip : LipschitzWith ‖LinearMap.toContinuousLinearMap (Matrix.toLin' (-I • H))‖₊
      (fun x : Fin 2 → ℂ => -I • (H *ᵥ x)) := by
    have h := (LinearMap.toContinuousLinearMap (Matrix.toLin' (-I • H))).lipschitzWith
    convert h using 1
    funext x
    simp
  have huniq : ψ = rabiSol m Ω :=
    ODE_solution_unique_univ (v := fun _ x => -I • (H *ᵥ x)) (s := fun _ => Set.univ)
      (t₀ := 0) (fun _ => hLip.lipschitzOnWith)
      (fun t => ⟨hSchr t, trivial⟩) (fun t => ⟨rabiSol_hasDerivAt ωa g n t, trivial⟩)
      (by rw [hInit]; funext i; fin_cases i <;> simp [rabiSol])
  have hphase : Complex.normSq (Complex.exp (-(I * m * t))) = 1 := by
    rw [show -(I * (m : ℂ) * (t : ℂ)) = ((-(m * t) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hcos : Complex.cos (Ω * t) = ((Real.cos (Ω * t) : ℝ) : ℂ) := by push_cast; rfl
  have hsin : Complex.sin (Ω * t) = ((Real.sin (Ω * t) : ℝ) : ℂ) := by push_cast; rfl
  rw [huniq]
  constructor
  · simp only [rabiSol, Fin.isValue, cons_val_zero, Complex.normSq_mul, hphase, hcos,
      Complex.normSq_ofReal, one_mul]
    ring
  · simp only [rabiSol, Fin.isValue, cons_val_one, cons_val_zero, Complex.normSq_mul, hphase, hsin,
      Complex.normSq_ofReal, Complex.normSq_neg, Complex.normSq_I, one_mul]
    ring

/-- **Vacuum Rabi oscillation.** On resonance, an excited atom in the empty cavity (`|e, 0⟩`)
stays excited with probability `cos²(g t)` and has emitted a photon (`|g, 1⟩`) with probability
`sin²(g t)`. -/
theorem vacuum_rabi (ωc ωa g : ℝ) (hRes : ωa = ωc) (ψ : ℝ → Fin 2 → ℂ)
    (hSchr : ∀ t, HasDerivAt ψ (-I • ((jcBlock ωc ωa g 0).map Complex.ofReal *ᵥ ψ t)) t)
    (hInit : ψ 0 = ![1, 0]) (t : ℝ) :
    Complex.normSq (ψ t 0) = Real.cos (g * t) ^ 2 ∧
      Complex.normSq (ψ t 1) = Real.sin (g * t) ^ 2 := by
  have h := resonant_rabi ωc ωa g 0 hRes ψ hSchr hInit t
  simpa using h

end Coelestis.AMOPhysics
