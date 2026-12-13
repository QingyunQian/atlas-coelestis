import Coelestis.Correlation.MollerPlesset

/-!
# Tests for CR-04 · Møller–Plesset perturbation theory

1. **Two-level known answer**: `e = (0, 2)`, `W = σₓ`: `E⁽²⁾ = −|W₁₀|² / (2 − 0) = −1/2 < 0`, the
   λ² coefficient of the exact lowest eigenvalue `1 − √(1 + λ²)`.
2. **Minimal-basis H₂ toy** (the hypotheses of `moller_plesset` hold together, with a nonzero
   coupling): four spin-orbitals `0 = σ_g↑, 1 = σ_g↓, 2 = σ_u↑, 3 = σ_u↓` with
   `ε = (−1, −1, 1, 1)`, two electrons, HF determinant `occ = {0, 1}`. The fluctuation potential
   couples `Φ₀` only to the double excitation `{2, 3}`, with amplitude `K`, and `⟨ij||ab⟩` is `±K`
   for `{i, j} = {0, 1}`, `{a, b} = {2, 3}` (antisymmetric) and `0` otherwise. By hand,
   `E⁽²⁾ = −K² / (2ε_u − 2ε_g) = −K²/4`; the ¼-formula gives the same from its four nonzero terms.
   Also `E⁽⁰⁾ = 2ε_g = −2` and `E⁽⁰⁾ + E⁽¹⁾ = ⟨Φ₀|H|Φ₀⟩ = −2`.
-/

namespace Coelestis.Correlation.Test.MollerPlesset

open Matrix Coelestis.QuantumFoundations Coelestis.Correlation

/-! ### 1. Two-level system -/

theorem twoLevel_mp2 : mp2Energy ![0, 2] !![0, 1; 1, 0] 0 = -1 / 2 := by
  have h : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [mp2Energy, h]
  simp
  norm_num

/-- `E⁽²⁾ < 0` from the general theorem (non-vacuity of `mp2Energy_neg`). -/
example : mp2Energy ![0, 2] !![0, 1; 1, 0] 0 < 0 :=
  mp2Energy_neg _ _ _ (fun n hn => by fin_cases n <;> simp_all)
    ⟨1, by decide, by simp⟩

/-! ### 2. Minimal-basis H₂ -/

/-- Orbital energies `ε_g = −1`, `ε_u = 1`. -/
def ε₂ : Fin 4 → ℝ := ![-1, -1, 1, 1]

/-- The HF determinant `σ_g↑ σ_g↓`. -/
def g₀ : Determinant (Fin 4) 2 := ⟨{0, 1}, rfl⟩

/-- The double excitation `σ_u↑ σ_u↓`. -/
def d₀ : Determinant (Fin 4) 2 := ⟨{2, 3}, rfl⟩

/-- Fluctuation potential coupling only `Φ₀` and the double excitation, with real amplitude `K`. -/
noncomputable def W₂ (K : ℝ) : Matrix (Determinant (Fin 4) 2) (Determinant (Fin 4) 2) ℂ :=
  fun s t => if (s = d₀ ∧ t = g₀) ∨ (s = g₀ ∧ t = d₀) then (K : ℂ) else 0

/-- Sign of the ordered pair `(p, q)` relative to `(x, y)`. -/
def sgn (p q x y : Fin 4) : ℤ := if p = x ∧ q = y then 1 else if p = y ∧ q = x then -1 else 0

/-- Antisymmetrized integrals `⟨ij||ab⟩ = K · sgn(i, j; 0, 1) · sgn(a, b; 2, 3)`. -/
noncomputable def A₂ (K : ℝ) (i j a b : Fin 4) : ℂ :=
  (K : ℂ) * (sgn i j 0 1 : ℂ) * (sgn a b 2 3 : ℂ)

theorem g₀_ne_d₀ : g₀ ≠ d₀ := by decide

theorem aufbau₂ : ∀ i ∈ g₀.val, ∀ a ∉ g₀.val, ε₂ i < ε₂ a := by
  intro i hi a ha
  simp only [g₀, Finset.mem_insert, Finset.mem_singleton] at hi ha
  fin_cases i <;> fin_cases a <;> simp_all [ε₂]

theorem W₂_hermitian (K : ℝ) : (W₂ K).IsHermitian := by
  ext s t
  simp only [conjTranspose_apply, W₂]
  by_cases h : (s = d₀ ∧ t = g₀) ∨ (s = g₀ ∧ t = d₀)
  · have h' : (t = d₀ ∧ s = g₀) ∨ (t = g₀ ∧ s = d₀) := by tauto
    simp only [h, h', ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
  · have h' : ¬((t = d₀ ∧ s = g₀) ∨ (t = g₀ ∧ s = d₀)) := by tauto
    simp only [h, h', ↓reduceIte, star_zero]

theorem A₂_occ (K : ℝ) : ∀ i j a b, A₂ K j i a b = -A₂ K i j a b := by
  have h : ∀ p q : Fin 4, sgn q p 0 1 = -sgn p q 0 1 := by decide
  intro i j a b
  simp only [A₂, h i j]
  push_cast
  ring

theorem A₂_virt (K : ℝ) : ∀ i j a b, A₂ K i j b a = -A₂ K i j a b := by
  have h : ∀ p q : Fin 4, sgn q p 2 3 = -sgn p q 2 3 := by decide
  intro i j a b
  simp only [A₂, h a b]
  push_cast
  ring

theorem rank_d₀ : excitationRank g₀ d₀ = 2 := by decide

theorem off_W₂ (K : ℝ) (s : Determinant (Fin 4) 2) (hsg : s ≠ g₀) (hsd : s ≠ d₀) :
    mpHamiltonian (detEnergy ε₂) (W₂ K) s g₀ = 0 := by
  simp [mpHamiltonian, W₂, hsg, hsd]

theorem brillouin₂ (K : ℝ) :
    ∀ s, excitationRank g₀ s = 1 → mpHamiltonian (detEnergy ε₂) (W₂ K) s g₀ = 0 := by
  intro s hs
  refine off_W₂ K s ?_ ?_
  · rintro rfl; simp [excitationRank] at hs
  · rintro rfl; rw [rank_d₀] at hs; omega

theorem twoBody₂ (K : ℝ) :
    ∀ s, 2 < excitationRank g₀ s → mpHamiltonian (detEnergy ε₂) (W₂ K) s g₀ = 0 := by
  intro s hs
  refine off_W₂ K s ?_ ?_
  · rintro rfl; simp [excitationRank] at hs
  · rintro rfl; rw [rank_d₀] at hs; omega

theorem doubles₂ (K : ℝ) : ∀ (s : Determinant (Fin 4) 2) (i j a b : Fin 4), i ≠ j → a ≠ b →
    g₀.val \ s.val = {i, j} → s.val \ g₀.val = {a, b} →
    Complex.normSq (W₂ K s g₀) = Complex.normSq (A₂ K i j a b) := by
  intro s i j a b hij hab h1 h2
  -- `s` has no occupied orbital, hence `s = {2, 3}`.
  have hcard : (s.val \ g₀.val).card = s.val.card := by rw [h2, Finset.card_pair hab, s.2]
  have hsub : s.val ⊆ s.val \ g₀.val :=
    (Finset.eq_of_subset_of_card_le Finset.sdiff_subset hcard.symm.le).symm ▸ subset_rfl
  have hs : s = d₀ := by
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hvirt : ∀ y : Fin 4, y ∉ g₀.val → y ∈ d₀.val := by decide
      exact hvirt x (Finset.mem_sdiff.mp (hsub hx)).2
    · rw [s.2]; rfl
  subst hs
  have hi : i ∈ g₀.val \ d₀.val := by rw [h1]; simp
  have hj : j ∈ g₀.val \ d₀.val := by rw [h1]; simp
  have ha : a ∈ d₀.val \ g₀.val := by rw [h2]; simp
  have hb : b ∈ d₀.val \ g₀.val := by rw [h2]; simp
  simp only [g₀, d₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi hj ha hb
  have hW : W₂ K d₀ g₀ = K := by simp [W₂]
  rw [hW]
  rcases hi with ⟨hi | hi, -⟩ <;> rcases hj with ⟨hj | hj, -⟩ <;>
    rcases ha with ⟨ha | ha, -⟩ <;> rcases hb with ⟨hb | hb, -⟩ <;>
    subst hi hj ha hb <;> simp_all [A₂, sgn]

theorem hnd₂ : FQChem.StatePrep.PerturbationTheory.Nondegenerate (detEnergy ε₂) g₀ :=
  fun i hi => ne_of_gt (detEnergy_lt_of_aufbau ε₂ g₀ aufbau₂ i hi)

/-- The ¼-formula for the toy, evaluated by hand: four nonzero terms `K² / (−1 − 1 − 1 − 1)`. -/
theorem h2_formula (K : ℝ) :
    (1 / 4) * ∑ i ∈ g₀.val, ∑ j ∈ g₀.val, ∑ a ∈ g₀.valᶜ, ∑ b ∈ g₀.valᶜ,
      Complex.normSq (A₂ K i j a b) / (ε₂ i + ε₂ j - ε₂ a - ε₂ b) = -K ^ 2 / 4 := by
  have hc : (g₀.val)ᶜ = {2, 3} := by decide
  rw [hc]
  simp [g₀, A₂, sgn, ε₂, Complex.normSq_ofReal]
  ring

/-- Test 2 (non-vacuity and known answer): the explicit Rayleigh–Schrödinger solution for the
minimal-basis H₂ toy satisfies all hypotheses of `moller_plesset`, and its energies are
`E⁽⁰⁾ = −2`, `E⁽⁰⁾ + E⁽¹⁾ = ⟨Φ₀|H|Φ₀⟩ = −2`, `E⁽²⁾ = −K²/4 ≤ 0`. -/
theorem h2_moller_plesset (K : ℝ) :
    rsEnergy (detEnergy ε₂) (W₂ K) g₀ 0 = -2 ∧
      rsEnergy (detEnergy ε₂) (W₂ K) g₀ 0 + rsEnergy (detEnergy ε₂) (W₂ K) g₀ 1 = -2 ∧
      rsEnergy (detEnergy ε₂) (W₂ K) g₀ 2 = ((-K ^ 2 / 4 : ℝ) : ℂ) := by
  have hRS := rsEquations_rsState (detEnergy ε₂) (W₂ K) g₀ hnd₂
  obtain ⟨h0, h01, h2, -⟩ := moller_plesset ε₂ (W₂ K) g₀ aufbau₂ (W₂_hermitian K) (A₂ K)
    (A₂_occ K) (A₂_virt K) (brillouin₂ K) (twoBody₂ K) (doubles₂ K) _ _ hRS
  have hE0 : (∑ i ∈ g₀.val, ε₂ i) = -2 := by
    simp [g₀, ε₂]; norm_num
  refine ⟨by rw [h0, hE0]; push_cast; ring, ?_, by rw [h2, h2_formula]⟩
  rw [h01, hRS.reference]
  have hgg : W₂ K g₀ g₀ = 0 := by simp [W₂, g₀_ne_d₀]
  simp [mpHamiltonian, dotProduct, Pi.single_apply, hgg]
  rw [show detEnergy ε₂ g₀ = ∑ i ∈ g₀.val, ε₂ i from rfl, hE0]
  push_cast
  ring

end Coelestis.Correlation.Test.MollerPlesset
