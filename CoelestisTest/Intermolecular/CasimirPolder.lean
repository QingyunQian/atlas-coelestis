import Coelestis.Intermolecular.CasimirPolder

/-! # Tests for the finite-oscillator Casimir–Polder formula -/

open MeasureTheory Set Coelestis.Intermolecular

/-- Positive frequencies admit a nontrivial two-oscillator model; at zero frequency
the two terms contribute 3 and 7/4. -/
example :
    ∃ (frequency strength : Fin 2 → ℝ),
      (∀ i, 0 < frequency i) ∧ oscillatorPolarizability frequency strength 0 = 19 / 4 := by
  refine ⟨![1, 2], ![3, 7], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [oscillatorPolarizability, Fin.sum_univ_two]

/-- Two unit-strength oscillators with the same unit frequency give C₆ = 3/4. -/
example :
    (3 / Real.pi) *
      (∫ ω in Ioi (0 : ℝ), oscillatorPolarizability (fun _ : Fin 1 => 1) (fun _ => 1) ω *
        oscillatorPolarizability (fun _ : Fin 1 => 1) (fun _ => 1) ω) = 3 / 4 := by
  rw [casimir_polder_eq_london_sum _ _ _ _ (fun _ => by norm_num) (fun _ => by norm_num)]
  norm_num

/-- Unit strengths at frequencies 1 and 2 give C₆ = 1/4. -/
example :
    (3 / Real.pi) *
      (∫ ω in Ioi (0 : ℝ), oscillatorPolarizability (fun _ : Fin 1 => 1) (fun _ => 1) ω *
        oscillatorPolarizability (fun _ : Fin 1 => 2) (fun _ => 1) ω) = 1 / 4 := by
  rw [casimir_polder_eq_london_sum _ _ _ _ (fun _ => by norm_num) (fun _ => by norm_num)]
  norm_num
