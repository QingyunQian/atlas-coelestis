import Mathlib

namespace CatalysisHopfERK.FeliuKaihnsa

open Matrix Polynomial
noncomputable section

def planarFull (a b d u w v t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(d-a^2*t)*u, (a*t+b*v)*w; a*(t+v)*u, -(t+v)*w]

def planarDeleted (a b d u w v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![d*u, b*v*w; a*v*u, -v*w]

theorem planar_discriminants (a b : ℕ) (d u w v t : ℝ)
    (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (ht : 0 < t) :
    let M := planarFull a b d u w v t
    let P := planarDeleted a b d u w v
    0 ≤ M.trace^2 - 4*M.det ∧ 0 ≤ P.trace^2 - 4*P.det := by
  have disc (i j k l : ℝ) (hj : 0 ≤ j) (hk : 0 ≤ k) :
      0 ≤ (i+l)^2-4*(i*l-j*k) := by nlinarith [sq_nonneg (i-l), mul_nonneg hj hk]
  dsimp only
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
  change 0 ≤ (_ + _)^2 - 4 * (_ * _ - _ * _) ∧ 0 ≤ (_ + _)^2 - 4 * (_ * _ - _ * _)
  exact ⟨disc _ _ _ _ (by dsimp [planarFull]; positivity) (by dsimp [planarFull]; positivity), disc _ _ _ _ (by dsimp [planarDeleted]; positivity) (by dsimp [planarDeleted]; positivity)⟩

theorem planar_charpoly_containment (a b : ℕ) (d u w v t : ℝ)
    (hu : 0 < u) (hw : 0 < w) (hv : 0 < v) (ht : 0 < t) :
    ∃ u' w' : ℝ, 0 < u' ∧ 0 < w' ∧
      (planarDeleted a b d u' w' v).charpoly = (planarFull a b d u w v t).charpoly := by
  let T := (d-(a:ℝ)^2*t)*u-(t+v)*w
  let F := fun r : ℝ => d*u*r^2 - T*r - (t+v)*w
  have h0 : F 0 < 0 := by dsimp [F]; nlinarith [mul_pos (add_pos ht hv) hw]
  have h1 : 0 ≤ F 1 := by
    dsimp [F,T]
    nlinarith [mul_nonneg (sq_nonneg (a:ℝ)) (mul_pos ht hu).le]
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (f := F) (by dsimp [F]; fun_prop) (Set.mem_Icc.mpr ⟨h0.le,h1⟩)
  have hr' : 0 < r := lt_of_le_of_ne hr.1 (fun e => h0.ne (e ▸ h))
  refine ⟨u*r,(t+v)*w/(v*r),by positivity,by positivity,?_⟩
  have htrace : (planarDeleted a b d (u*r) ((t+v)*w/(v*r)) v).trace =
      (planarFull a b d u w v t).trace := by
    simp [planarFull, planarDeleted, Matrix.trace_fin_two]
    field_simp [hr'.ne', hv.ne']
    dsimp [F,T] at h
    linear_combination h
  have hdet : (planarDeleted a b d (u*r) ((t+v)*w/(v*r)) v).det =
      (planarFull a b d u w v t).det := by
    simp [planarFull, planarDeleted, Matrix.det_fin_two]
    field_simp
    ring
  simp only [Matrix.charpoly_fin_two, htrace, hdet]

end
end CatalysisHopfERK.FeliuKaihnsa
