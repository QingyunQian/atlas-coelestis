import Conjectures.PerdewSunFx.N2.ShellKernels

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2

open Set Real MeasureTheory

noncomputable section

/-- A latitude average of a binary spin is only required to lie in [-1,1].
Both moments use normalized solid angle. -/
theorem binary_shell_dipole {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1:ℝ) 1) (hb : ∀ z ∈ Icc (-1:ℝ) 1, |f z| ≤ 1) :
    let m := (∫ z in (-1:ℝ)..1, f z)/2
    let d := (∫ z in (-1:ℝ)..1, z*f z)/2
    |d| ≤ (1-m^2)/2 := by
  dsimp only
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have aux (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (-1:ℝ) 1)
      (hg' : ∀ z ∈ Icc (-1:ℝ) 1, |g z| ≤ 1) :
      (∫ z in (-1:ℝ)..1, z*g z)/2 ≤ (1-((∫ z in (-1:ℝ)..1, g z)/2)^2)/2 := by
    let m := (∫ z in (-1:ℝ)..1, g z)/2
    have B := intervalIntegral.integral_mono_on hab hg (g := fun _ => (1:ℝ)) (by simp)
      (fun z hz => (abs_le.mp (hg' z hz)).2)
    have A := intervalIntegral.integral_mono_on hab (f := fun _ => (-1:ℝ)) (by simp) hg
      (fun z hz => (abs_le.mp (hg' z hz)).1)
    norm_num at A B
    have ml : -1 ≤ -m := by dsimp [m]; linarith
    have mr : -m ≤ 1 := by dsimp [m]; linarith
    have ac : Continuous (fun z : ℝ => |z+m|) := by fun_prop
    have split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (ac.intervalIntegrable (-1) (-m)) (ac.intervalIntegrable (-m) 1)
    have il : (∫ z in (-1:ℝ)..(-m), |z+m|) = ∫ z in (-1:ℝ)..(-m), -(z+m) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ml]
      exact fun z hz => abs_of_nonpos (by linarith [hz.2])
    have ir : (∫ z in (-m)..(1:ℝ), |z+m|) = ∫ z in (-m)..(1:ℝ), z+m := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le mr]
      exact fun z hz => abs_of_nonneg (by linarith [hz.1])
    have primitive (a b : ℝ) : (∫ z in a..b, z+m) = (b^2-a^2)/2 + (b-a)*m := by
      rw [intervalIntegral.integral_add (f := fun z : ℝ => z) (g := fun _ => m) (μ := volume) (continuous_id.intervalIntegrable a b) intervalIntegrable_const]
      simp [integral_id,smul_eq_mul]
    rw [il,ir,intervalIntegral.integral_neg,primitive,primitive] at split
    have zg : IntervalIntegrable (fun z => z*g z) volume (-1:ℝ) 1 :=
      hg.continuousOn_mul continuous_id.continuousOn
    have mg : IntervalIntegrable (fun z => m*g z) volume (-1:ℝ) 1 := hg.const_mul m
    have h := intervalIntegral.integral_mono_on hab (zg.add mg) (ac.intervalIntegrable _ _)
      (fun z hz => show z*g z + m*g z ≤ |z+m| from calc
        _ ≤ |(z+m)*g z| := by rw [add_mul]; exact le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hg' z hz))
    change (∫ z in (-1:ℝ)..1, z*g z + m*g z) ≤ _ at h
    rw [intervalIntegral.integral_add zg mg, intervalIntegral.integral_const_mul] at h
    dsimp [m] at *
    linarith only [h,split]
  apply abs_le.mpr
  refine ⟨?_,aux f hf hb⟩
  have h := aux (-f) hf.neg (fun z hz => by simpa using hb z hz)
  simp only [Pi.neg_apply,mul_neg,intervalIntegral.integral_neg] at h
  linarith only [h]

/-- Relative spin-energy budget at a shell: the monopole factor is 2/3,
the dipole factor is 1, and all higher multipoles cost at most 3/5. -/
theorem binary_shell_power_bound (m d : ℝ) (hm : |m| ≤ 1)
    (hd : |d| ≤ (1-m^2)/2) :
    (2/3)*m^2 + 3*d^2 + (3/5)*(1-m^2-3*d^2) ≤ 9/10 := by
  have h := (sq_le_one_iff_abs_le_one m).2 hm
  have h' := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at h'
  nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr h)]

end
end PerdewSunFx.N2
