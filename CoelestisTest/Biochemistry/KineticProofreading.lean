import Coelestis.Biochemistry.KineticProofreading
namespace Coelestis.Biochemistry
/-- Three independent rejection factors of 1/2 give wrong/right ratio 1/8. -/
example : (1 / 2 : ℝ) ^ (2 + 1) = 1 / 8 := by norm_num
example : (fun n : ℕ => (1 / 4 : ℝ) ^ n) 2 /
    (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 = 1 / 4 := by norm_num

/-- A concrete sequence satisfies all recurrence assumptions and has ratio `1/8` after two stages. -/
example : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 2 /
    (fun _ : ℕ => (1 : ℝ)) 2 = 1 / 8 := by
  have h := sequential_selection_flux_ratio (1 / 2)
    (fun _ => 1) (fun n => (1 / 2 : ℝ) ^ (n + 1)) (fun _ => 1)
    (by norm_num) (by intro n; simp) (by intro n; simp [pow_succ, mul_comm]) 2 (by norm_num)
  norm_num at h ⊢
end Coelestis.Biochemistry
