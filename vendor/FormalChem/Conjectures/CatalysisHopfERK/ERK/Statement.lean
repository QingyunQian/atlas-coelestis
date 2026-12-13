import Conjectures.CatalysisHopfERK.ERK.Sharpness
import Conjectures.CatalysisHopfERK.ERK.StableCount
import Conjectures.CatalysisHopfERK.ERK.UpperBound
import Conjectures.CatalysisHopfERK.ERK.Jacobian
import Conjectures.CatalysisHopfERK.ERK.WitnessFull
import Conjectures.CatalysisHopfERK.ERK.WitnessKonZero

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics

theorem erkFull_five_posEquilibria : ∃ (k : Rates (Fin 18)) (x₀ : State) (x : Fin 5 → State),
    PosRates k ∧ IsPos x₀ ∧ totals x₀ = (107/25,37/10,1) ∧ Function.Injective x ∧
    ∀ i, erkFullNet.PosCompatClass x₀ (x i) ∧ erkFullNet.IsPosEquilibrium k (x i) := by
  obtain ⟨x,hi,h⟩ := FullWitness.witness
  refine ⟨FullWitness.rates,x 0,x,FullWitness.positive_rates,(h 0).1.1,(h 0).2,hi,fun i => ?_⟩
  exact ⟨⟨(h i).1.1,(erkFull_compat _ _).2 ((h i).2.trans (h 0).2.symm)⟩,(h i).1⟩

theorem erkKonZero_three_posEquilibria : ∃ (k : Rates (Fin 17)) (x₀ : State) (x : Fin 3 → State),
    PosRates k ∧ IsPos x₀ ∧ totals x₀ = (5,7/5,1) ∧ Function.Injective x ∧
    ∀ i, erkKonZeroNet.PosCompatClass x₀ (x i) ∧ erkKonZeroNet.IsPosEquilibrium k (x i) := by
  obtain ⟨x,hi,h⟩ := KonZeroWitness.witness
  refine ⟨KonZeroWitness.rates,x 0,x,KonZeroWitness.positive_rates,(h 0).1.1,(h 0).2,hi,fun i => ?_⟩
  exact ⟨⟨(h i).1.1,(erkKonZero_compat _ _).2 ((h i).2.trans (h 0).2.symm)⟩,(h i).1⟩

theorem erkFull_atMost_five_posEquilibria {k : Rates (Fin 18)} (hk : PosRates k)
    {x₀ : State} (hx₀ : IsPos x₀) (S : Finset State)
    (h : ∀ x ∈ S, erkFullNet.PosCompatClass x₀ x ∧ erkFullNet.IsPosEquilibrium k x) :
    S.card ≤ 5 := by
  have bound := equilibrium_count (full_admissible hk) hx₀ S (fun x hx =>
    ⟨(h x hx).2.1,(erkFull_massActionVF k x).symm.trans (h x hx).2.2,(erkFull_compat _ _).1 (h x hx).1.2⟩)
  have hq : 0 < (effective k).rebind := div_pos (div_pos (hk 4) (hk 17)) (effective_valid (full_admissible hk)).h13
  rw [((effective k).degree_full (effective_valid (full_admissible hk)) _ _ _ hq).1] at bound
  omega

theorem erkKonZero_atMost_three_posEquilibria {k : Rates (Fin 17)} (hk : PosRates k)
    {x₀ : State} (hx₀ : IsPos x₀) (S : Finset State)
    (h : ∀ x ∈ S, erkKonZeroNet.PosCompatClass x₀ x ∧ erkKonZeroNet.IsPosEquilibrium k x) :
    S.card ≤ 3 := by
  have bound := equilibrium_count (extend_admissible hk) hx₀ S (fun x hx =>
    ⟨(h x hx).2.1,(erkKonZero_massActionVF k x).symm.trans (h x hx).2.2,(erkKonZero_compat _ _).1 (h x hx).1.2⟩)
  have hq : (effective (extendRates k)).rebind = 0 := by simp [Parameters.rebind,effective,extendRates]
  rw [((effective (extendRates k)).degree_zero (effective_valid (extend_admissible hk)) _ _ _ hq).1] at bound
  omega

theorem erkFull_atMost_three_stable_posEquilibria {k : Rates (Fin 18)} (hk : PosRates k)
    {x₀ : State} (hx₀ : IsPos x₀) (S : Finset State)
    (h : ∀ x ∈ S, erkFullNet.PosCompatClass x₀ x ∧ IsHurwitzStable erkFullNet k x) :
    S.card ≤ 3 := by
  have bound := stable_count erkFullNet k k (erkFull_massActionVF k) (full_admissible hk)
    erkFull_compat hx₀ (erkFull_atMost_five_posEquilibria hk hx₀) S h
  omega

theorem erkKonZero_atMost_two_stable_posEquilibria {k : Rates (Fin 17)} (hk : PosRates k)
    {x₀ : State} (hx₀ : IsPos x₀) (S : Finset State)
    (h : ∀ x ∈ S, erkKonZeroNet.PosCompatClass x₀ x ∧ IsHurwitzStable erkKonZeroNet k x) :
    S.card ≤ 2 := by
  have bound := stable_count erkKonZeroNet k (extendRates k) (erkKonZero_massActionVF k)
    (extend_admissible hk) erkKonZero_compat hx₀ (erkKonZero_atMost_three_posEquilibria hk hx₀) S h
  omega

theorem erkFull_disproves_conjecture_5_10 :
    ∃ (k : Rates (Fin 18)) (x₀ : State) (x : Fin 5 → State),
      k = FullWitness.rates ∧ PosRates k ∧ IsPos x₀ ∧ totals x₀ = (107/25,37/10,1) ∧
      Function.Injective x ∧
      (∀ i, erkFullNet.PosCompatClass x₀ (x i) ∧ erkFullNet.IsPosEquilibrium k (x i)) ∧
      IsHurwitzStable erkFullNet k (x 0) ∧ IsHurwitzStable erkFullNet k (x 2) ∧
      IsHurwitzStable erkFullNet k (x 4) := by
  obtain ⟨x₀,x,h₀,ht,hi,h,hst⟩ := full_witness_in_class
  exact ⟨FullWitness.rates,x₀,x,rfl,FullWitness.positive_rates,h₀,ht,hi,h,
    hst 0 (by decide),hst 2 (by decide),hst 4 (by decide)⟩

theorem erkKonZero_attains_three_posEquilibria_two_stable :
    ∃ (k : Rates (Fin 17)) (x₀ : State) (x : Fin 3 → State),
      k = KonZeroWitness.rates ∧ PosRates k ∧ IsPos x₀ ∧ totals x₀ = (5,7/5,1) ∧
      Function.Injective x ∧
      (∀ y, erkKonZeroNet.PosCompatClass x₀ y ∧ erkKonZeroNet.IsPosEquilibrium k y ↔ ∃ i, y=x i) ∧
      (∀ y, erkKonZeroNet.PosCompatClass x₀ y ∧ IsHurwitzStable erkKonZeroNet k y ↔ y=x 0 ∨ y=x 2) := by
  classical
  obtain ⟨x₀,x,h₀,ht,hi,h,hst⟩ := konZero_witness_in_class
  let f : Fin 2 → Fin 3 := ![0,2]
  have hfi : Function.Injective f := by decide
  have he (i : Fin 2) : (f i).val % 2 = 0 := by fin_cases i <;> decide
  refine ⟨KonZeroWitness.rates,x₀,x,rfl,KonZeroWitness.positive_rates,h₀,ht,hi,
    exhaustive_family hi h (erkKonZero_atMost_three_posEquilibria KonZeroWitness.positive_rates h₀),?_⟩
  have hs := exhaustive_family (hi.comp hfi) (fun i => And.intro (h (f i)).1 (hst (f i) (he i)))
    (erkKonZero_atMost_two_stable_posEquilibria KonZeroWitness.positive_rates h₀)
  intro y
  rw [hs]
  constructor
  · rintro ⟨i,hyi⟩
    fin_cases i <;> first | exact Or.inl hyi | exact Or.inr hyi
  · rintro (hyi | hyi)
    · exact ⟨0,hyi⟩
    · exact ⟨1,hyi⟩

end CatalysisHopfERK.ERK
