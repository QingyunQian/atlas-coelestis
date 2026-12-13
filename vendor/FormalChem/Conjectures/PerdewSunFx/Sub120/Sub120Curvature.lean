import Conjectures.PerdewSunFx.Sub120.Sub120Radial

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120
open Set
noncomputable section

private theorem chord_of_curvature (f : ℝ → ℝ) {a b K t : ℝ} (ab : a ≤ b) (hK : 0 ≤ K)
    (hf : Differentiable ℝ f) (hd : ∀ z ∈ Icc a b, DifferentiableAt ℝ (deriv f) z)
    (bound : ∀ z ∈ Icc a b, |deriv (deriv f) z| ≤ K) (ht : t ∈ Icc 0 1) :
    |f (mix t a b) - mix t (f a) (f b)| ≤ K*(b-a)^2/8 := by
  have upper (e : ℝ) (s : |e| ≤ 1) :
      e*(f (mix t a b)-mix t (f a) (f b)) ≤ K/2*t*(1-t)*(b-a)^2 := by
    let g := fun z : ℝ => K/2*z^2+e*f z
    have first (z : ℝ) : HasDerivAt g (K*z+e*deriv f z) z := by
      convert (((hasDerivAt_pow 2 z).const_mul (K/2)).add ((hf z).hasDerivAt.const_mul e)) using 1
      ring
    have cv : ConvexOn ℝ (Icc a b) g := by
      apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (f' := fun z => K*z+e*deriv f z)
        (f'' := fun z => K+e*deriv (deriv f) z) (fun z _ => (first z).continuousAt.continuousWithinAt)
        (fun z _ => (first z).hasDerivWithinAt)
      · intro z hz
        convert ((((hasDerivAt_id z).const_mul K).add (((hd z (interior_subset hz)).hasDerivAt).const_mul e)).hasDerivWithinAt) using 1 <;> first | rfl | simp
      · intro z hz
        have H := mul_le_mul s (bound z (interior_subset hz)) (abs_nonneg _) zero_le_one
        rw [← abs_mul,one_mul] at H
        linarith only [(abs_le.mp H).1]
    have H := cv.2 (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
    simp only [smul_eq_mul,g] at H
    dsimp only [mix]
    linarith only [H]
  have H : K/2*t*(1-t)*(b-a)^2 ≤ K*(b-a)^2/8 := by
    nlinarith only [mul_nonneg (mul_nonneg hK (sq_nonneg (b-a))) (sq_nonneg (t-1/2))]
  apply abs_le.mpr
  constructor
  · linarith only [(upper (-1) (by norm_num)).trans H]
  · simpa using (upper 1 (by norm_num)).trans H

theorem si_local_chord {k a b t : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ Icc 0 1) :
    |sincPrim 1 (k*mix t a b) - mix t (sincPrim 1 (k*a)) (sincPrim 1 (k*b))| ≤
      (k/a+1/a^2)*(b-a)^2/8 := by
  let f := fun z : ℝ => sincPrim 1 (k*z)
  have h (z : ℝ) : HasDerivAt f (k*Real.sinc (k*z)) z := by
    have h' := (Real.continuous_sinc.integral_hasStrictDerivAt 0 (k*z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul k)
    simpa [f,sincPrim,sinc,Function.comp_def,mul_comm] using h'
  have d : deriv f = fun z => k*Real.sinc (k*z) := funext fun z => (h z).deriv
  apply chord_of_curvature f hab (by positivity) (fun z => (h z).differentiableAt) _ _ ht
  · intro z hz
    have zp := ha.trans_le hz.1
    have eq : deriv f =ᶠ[nhds z] (fun x => Real.sin (k*x)/x) := by
      rw [d]
      filter_upwards [Ioi_mem_nhds zp] with x hx
      rw [Real.sinc_of_ne_zero (mul_pos hk hx).ne']
      field_simp
    apply DifferentiableAt.congr_of_eventuallyEq _ eq
    fun_prop (disch := positivity)
  · intro z hz
    obtain ⟨za,_⟩ := hz
    have e := sincPrim_rescaled_curvature hk (ha.trans_le za)
    apply e.trans ((min_le_right _ _).trans _)
    exact add_le_add (div_le_div_of_nonneg_left hk.le ha za)
      (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ha) (by gcongr))

def curvatureDen (i : Nat) := if i=0 then 1 else i^2

theorem curvatureDen_pos (i : Nat) : 0 < curvatureDen i := by
  unfold curvatureDen; split_ifs with e
  · decide
  · exact pow_pos (Nat.pos_of_ne_zero e) _

def curvatureNum (i k : Nat) := if i=0 then k^2 else min (k^2*i^2) (2*(k*i*G+G^2))

theorem si_grid_chord (i h k : Nat) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |sincPrim 1 (k*mix t (coord i) (coord (i+h))) -
      mix t (sincPrim 1 (k*coord i)) (sincPrim 1 (k*coord (i+h)))| ≤
      ((curvatureNum i k : ℝ)/curvatureDen i)*(coord (i+h)-coord i)^2/16 := by
  have global := sincPrim_interpolation_error zero_le_one ht ((k:ℝ)*coord i) ((k:ℝ)*coord (i+h))
  have e : (1-t)*(k*coord i)+t*(k*coord (i+h)) = k*mix t (coord i) (coord (i+h)) := by unfold mix;ring
  rw [e] at global
  have glob : |sincPrim 1 (k*mix t (coord i) (coord (i+h))) -
      mix t (sincPrim 1 (k*coord i)) (sincPrim 1 (k*coord (i+h)))| ≤
      (k:ℝ)^2*(coord (i+h)-coord i)^2/16 := global.trans_eq (by ring)
  by_cases zi : i=0
  · simpa [curvatureDen,curvatureNum,zi] using glob
  by_cases small : k^2*i^2 ≤ 2*(k*i*G+G^2)
  · simpa [curvatureDen,curvatureNum,zi,min_eq_left small] using glob
  have ip : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero zi
  have kp : (0:ℝ) < k := by
    by_contra! e
    have z : k=0 := Nat.eq_zero_of_le_zero (by exact_mod_cast e)
    simp [z] at small
  have ab : coord i ≤ coord (i+h) := by unfold coord; gcongr; omega
  have pos : 0 < coord i := div_pos ip (by norm_num)
  apply (si_local_chord kp pos ab ht).trans_eq
  simp only [curvatureDen,curvatureNum,zi,ite_false,min_eq_right (le_of_not_ge small),coord,
    Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
  field_simp
  ring

end
end PerdewSunFx.Sub120
