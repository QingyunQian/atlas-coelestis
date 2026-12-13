import Coelestis.DefectsDiffusion.LatticeRandomWalk

/-!
# Tests for DD-05 · Lattice random walk

1. **Non-vacuity**: `d = 1 > 0`, any `a`, `Γ`, `t` satisfy the hypotheses; for `d = 1`, `a = 1`
   the jump set is `{+1, −1}` and the one-step average is computed by hand: `(1² + 1²)/2 = 1`.
   The general measure-theoretic theorem is tested on two independent fair `±1` jumps over
   `Bool × Bool`, exercising cancellation of the off-diagonal term; the zero-step boundary is also
   checked.
2. **Known answers, discrete time**: `d = 1, 2, 3`, jump length `a = 2`, `n = 5` jumps:
   `⟨|X₅|²⟩ = 5 · 4 = 20`; per axis `20/d`, i.e. `20`, `10`, `20/3`.
3. **Known answers, continuous time**: `Γ = 6`, `a = 1`, `t = 2`: `⟨r²⟩ = 12`, and
   `D = 6/(2d)` = `3`, `3/2`, `1` for `d = 1, 2, 3`, so `2 d D t = 12` and per axis `2 D t`
   = `12`, `6`, `4`.
4. **Hand check of the jump vectors**: in `d = 2`, `nnJump 2 a (0, false)` has coordinates
   `(−a, 0)`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### A nontrivial probability-space walk -/

/-- A fair sign, used as the one-step direction choice. -/
noncomputable def fairSign : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure fairSign := by
  constructor
  simp [fairSign, ENNReal.inv_two_add_inv_two, one_div]

lemma fairSign_map_not : fairSign.map not = fairSign := by
  rw [fairSign, Measure.map_smul, Measure.map_add _ _ measurable_from_top,
    Measure.map_dirac' measurable_from_top, Measure.map_dirac' measurable_from_top]
  all_goals first
    | exact measurable_from_top.aemeasurable
    | simp [add_comm]

/-- Product of two fair sign choices, giving a concrete two-step probability model. -/
noncomputable def fairPair : Measure (Bool × Bool) := fairSign.prod fairSign

instance : IsProbabilityMeasure fairPair := by
  constructor
  simp [fairPair]

/-- Two independent nearest-neighbour steps, one from each fair sign coordinate. -/
noncomputable def twoFairJumps : Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 1) :=
  fun k ω => if k = 0 then nnJump 1 1 (0, ω.1) else nnJump 1 1 (0, ω.2)

private lemma fairSign_map_jump_neg :
    fairSign.map (fun b => nnJump 1 1 (0, b)) =
      fairSign.map (fun b => -nnJump 1 1 (0, b)) := by
  let f : Bool → EuclideanSpace ℝ (Fin 1) := fun b => nnJump 1 1 (0, b)
  have hcomp : f ∘ not = fun b => -f b := by
    funext b
    cases b <;> ext i <;> fin_cases i <;> simp [f, nnJump]
  calc
    fairSign.map f = (fairSign.map not).map f := by rw [fairSign_map_not]
    _ = fairSign.map (f ∘ not) := by
      rw [Measure.map_map measurable_from_top measurable_from_top]
    _ = fairSign.map (fun b => -f b) := by rw [hcomp]

/-- Test: two independent fair nearest-neighbour steps exercise the cross term in the general
measure-theoretic theorem, giving zero mean displacement and mean-square displacement `2`. -/
example :
    (∫ ω, ∑ k, twoFairJumps k ω ∂fairPair) = 0 ∧
      (∫ ω, ‖∑ k : Fin 2, twoFairJumps k ω‖ ^ 2 ∂fairPair) = 2 := by
  have hmeas : ∀ k, AEStronglyMeasurable (twoFairJumps k) fairPair :=
    fun k => by
      fin_cases k
      · exact ((measurable_from_top : Measurable (fun b : Bool => nnJump 1 1 (0, b))).comp
          (measurable_fst : Measurable (Prod.fst : Bool × Bool → Bool))).aestronglyMeasurable
      · exact ((measurable_from_top : Measurable (fun b : Bool => nnJump 1 1 (0, b))).comp
          (measurable_snd : Measurable (Prod.snd : Bool × Bool → Bool))).aestronglyMeasurable
  have hjump : ∀ k, ∀ᵐ ω ∂fairPair,
      twoFairJumps k ω ∈ Set.range (nnJump 1 1) := by
    intro k
    filter_upwards with ω
    by_cases hk : k = 0
    · refine ⟨(0, ω.1), ?_⟩
      simp [twoFairJumps, hk]
    · refine ⟨(0, ω.2), ?_⟩
      simp [twoFairJumps, hk]
  have hsymm : ∀ k, fairPair.map (twoFairJumps k) =
      fairPair.map (fun ω => -twoFairJumps k ω) := by
    intro k
    fin_cases k
    · change (fairSign.prod fairSign).map
          ((fun b : Bool => nnJump 1 1 (0, b)) ∘ Prod.fst) =
        (fairSign.prod fairSign).map
          ((fun b : Bool => -nnJump 1 1 (0, b)) ∘ Prod.fst)
      rw [← Measure.map_map measurable_from_top measurable_fst,
        ← Measure.map_map measurable_from_top measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul]
      exact fairSign_map_jump_neg
    · change (fairSign.prod fairSign).map
          ((fun b : Bool => nnJump 1 1 (0, b)) ∘ Prod.snd) =
        (fairSign.prod fairSign).map
          ((fun b : Bool => -nnJump 1 1 (0, b)) ∘ Prod.snd)
      rw [← Measure.map_map measurable_from_top measurable_snd,
        ← Measure.map_map measurable_from_top measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
      exact fairSign_map_jump_neg
  have hsteps :
      (fun ω : Bool × Bool => nnJump 1 1 (0, ω.1)) ⟂ᵢ[fairPair]
        (fun ω => nnJump 1 1 (0, ω.2)) := by
    have hbase : (fun ω : Bool × Bool => ω.1) ⟂ᵢ[fairPair] (fun ω => ω.2) := by
      simpa [fairPair] using (indepFun_prod measurable_id measurable_id)
    exact hbase.comp
      (measurable_from_top : Measurable (fun b : Bool => nnJump 1 1 (0, b)))
      (measurable_from_top : Measurable (fun b : Bool => nnJump 1 1 (0, b)))
  have hindep : Pairwise fun i j => IndepFun (twoFairJumps i) (twoFairJumps j) fairPair := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact (hij rfl).elim
      · change (fun ω : Bool × Bool => nnJump 1 1 (0, ω.1)) ⟂ᵢ[fairPair]
          (fun ω => nnJump 1 1 (0, ω.2))
        exact hsteps
    · fin_cases j
      · change (fun ω : Bool × Bool => nnJump 1 1 (0, ω.2)) ⟂ᵢ[fairPair]
          (fun ω => nnJump 1 1 (0, ω.1))
        exact hsteps.symm
      · exact (hij rfl).elim
  simpa using latticeWalk_of_indep (μ := fairPair) (d := 1) (n := 2) (a := 1)
    twoFairJumps hmeas hjump hsymm hindep

/-- Test 1: one jump in `d = 1`, `a = 1`, computed directly from the definition. -/
example : walkMeanSq 1 1 1 = 1 := by
  simp [walkMeanSq, nnJump, PiLp.norm_single]

/-- Test 1 (agrees with the theorem). -/
example : walkMeanSq 1 1 1 = 1 := by
  rw [(latticeWalk_average one_pos 1 1).2]; norm_num

/-- Test 1: the mean displacement vanishes in `d = 1`. -/
example (a : ℝ) (n : ℕ) : walkMean 1 a n = 0 := (latticeWalk_average one_pos a n).1

/-- Test 1: zero-step boundary case for the measure-theoretic theorem. -/
example (a : ℝ) : ∫ ω, ‖∑ k : Fin 0, (fun (_ : Fin 0) (_ : Unit) =>
    (0 : EuclideanSpace ℝ (Fin 1))) k ω‖ ^ 2 ∂(Measure.dirac ()) = (0 : ℕ) * a ^ 2 :=
  (latticeWalk_of_indep (μ := Measure.dirac ()) a _ (fun k => k.elim0) (fun k => k.elim0)
    (fun k => k.elim0) (fun k => k.elim0)).2

/-- Test 4: hand check of one jump vector in `d = 2`. -/
example (a : ℝ) : nnJump 2 a (0, false) 0 = -a ∧ nnJump 2 a (0, false) 1 = 0 := by
  simp [nnJump]

/-- Test 2: `d = 1, 2, 3`, `a = 2`, `n = 5`: `⟨|X₅|²⟩ = 20`. -/
example : walkMeanSq 1 2 5 = 20 ∧ walkMeanSq 2 2 5 = 20 ∧ walkMeanSq 3 2 5 = 20 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [(latticeWalk_average (by norm_num) _ _).2]; norm_num

/-- Test 2: per axis, `20`, `10`, `20/3`. -/
example : walkAxisMeanSq 1 2 5 0 = 20 ∧ walkAxisMeanSq 2 2 5 1 = 10 ∧
    walkAxisMeanSq 3 2 5 2 = 20 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [latticeWalk_axisMeanSq (by norm_num)]; norm_num

/-- Test 3: `D = Γ a²/(2d)` for `Γ = 6`, `a = 1`: `3`, `3/2`, `1`. -/
example : diffusionCoeff 1 6 1 = 3 ∧ diffusionCoeff 2 6 1 = 3 / 2 ∧ diffusionCoeff 3 6 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> · simp [diffusionCoeff]; norm_num

/-- Test 3: `⟨r²⟩ = Γ a² t = 12` in `d = 1, 2, 3`. -/
example : poissonMeanSq 1 1 6 2 = 12 ∧ poissonMeanSq 2 1 6 2 = 12 ∧ poissonMeanSq 3 1 6 2 = 12 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [(poissonWalk_meanSq (by norm_num) _ _ _).1]; norm_num

/-- Test 3: per axis `2 D t` = `12`, `6`, `4`. -/
example : poissonAxisMeanSq 1 1 6 2 0 = 12 ∧ poissonAxisMeanSq 2 1 6 2 0 = 6 ∧
    poissonAxisMeanSq 3 1 6 2 0 = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [poissonWalk_axisMeanSq (by norm_num)]; simp [diffusionCoeff]; norm_num

end Coelestis.DefectsDiffusion.Test
