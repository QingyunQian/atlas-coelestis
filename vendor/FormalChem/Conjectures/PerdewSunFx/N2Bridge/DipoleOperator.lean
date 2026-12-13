import Conjectures.PerdewSunFx.N2Bridge.ShellForm
import Conjectures.PerdewSunFx.N2Bridge.DipoleProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.N2
open MeasureTheory Real Set Metric
open scoped ENNReal InnerProductSpace Interval

noncomputable section

private abbrev BoundedShell (f : UnitSphere3 → ℝ) := MemLp f ∞ sphereProbability

private def kz (t z : ℝ) := (√(1+t^2-2*t*z))⁻¹

def unitShellKernel (t : ℝ) (p : SpherePair) := kz t ⟪p.2.val,p.1.val⟫_ℝ

private theorem kz_cont {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) : ContinuousOn (kz t) (Icc (-1) 1) :=
  ((show Continuous (fun z : ℝ => √(1+t^2-2*t*z)) by fun_prop).continuousOn).inv₀
    (fun z hz => (sqrt_pos.2 (by nlinarith [sq_pos_of_pos (sub_pos.mpr h₁), mul_nonneg h₀.le (sub_nonneg.mpr hz.2)])).ne')

theorem unitShellKernel_continuous {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) : Continuous (unitShellKernel t) :=
  (kz_cont h₀ h₁).comp_continuous (by fun_prop) fun p => abs_le.mp (by
    simpa [mem_sphere_zero_iff_norm.mp p.1.2, mem_sphere_zero_iff_norm.mp p.2.2] using
      abs_real_inner_le_norm p.2.val p.1.val)

private theorem kernel_linear {t : ℝ} (ht : 0 < t) (h₁ : t < 1) (w : UnitSphere3) (u : Point3) :
    (∫ η : UnitSphere3, unitShellKernel t (w,η) * shellLinear u η ∂sphereProbability) =
      t/3*shellLinear u w := by
  rw [show (fun η => unitShellKernel t (w,η)*shellLinear u η) =
    (fun η : UnitSphere3 => kz t ⟪η.val,w.val⟫_ℝ * ⟪η.val,u⟫_ℝ) from rfl,
    sphere_zonal_linear_moment _ _ _ (kz_cont ht h₁)]
  have H := (shellAverage_monopole_dipole 1 t ht h₁).2
  simp only [shellAverage,id_eq,one_pow, mul_one, one_mul, div_eq_mul_inv] at H
  change _ = t/3*⟪w.val,u⟫_ℝ
  congr 1
  calc
    _ = (1/2)*∫ z in (-1:ℝ)..1, kz t z*z := sphereProbability_integral_zonal w (f := fun z => kz t z*z) (by unfold kz; fun_prop)
    _ = t/3 := by simpa [kz, div_eq_mul_inv, mul_comm] using H

private theorem form_sub {K : SpherePair → ℝ} (hK : Continuous K) {f g v : UnitSphere3 → ℝ}
    (hf : BoundedShell f) (hg : BoundedShell g) (hv : BoundedShell v) :
    shellForm K f (g-v) = shellForm K f g - shellForm K f v := by
  unfold shellForm; simp only [Pi.sub_apply, mul_sub]
  exact integral_sub (shellForm_integrable hK hf hg) (shellForm_integrable hK hf hv)

private theorem form_linear {t : ℝ} (ht : 0 < t) (h₁ : t < 1) {f : UnitSphere3 → ℝ} (hf : BoundedShell f) (u : Point3) :
    shellForm (unitShellKernel t) f (shellLinear u) = t/3 * ∫ w, f w * shellLinear u w ∂sphereProbability := by
  unfold shellForm
  rw [integral_prod _ (shellForm_integrable (unitShellKernel_continuous ht h₁) hf (shellLinear_memLp_top u)), ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  simp_rw [mul_left_comm (unitShellKernel t _) (f w), integral_const_mul, kernel_linear ht h₁]
  ring

private theorem projection_energy {f : UnitSphere3 → ℝ} (hf : BoundedShell f) :
    (∫ ω, (f ω-dipoleProjection f ω)^2 ∂sphereProbability) + (∫ ω, dipoleProjection f ω^2 ∂sphereProbability) =
    ∫ ω, f ω^2 ∂sphereProbability := by
  let u := (3:ℝ) • ∫ η : UnitSphere3, f η • η.val ∂sphereProbability
  let p := shellLinear u
  have hp := shellLinear_memLp_top u
  have hm := hf.sub hp
  have im : Integrable (fun x => (f x-p x)^2) sphereProbability := by simp only [sq]; exact (hm.mul (r := ∞) hm).integrable le_top
  have ip : Integrable (fun x => p x^2) sphereProbability := by simp only [sq]; exact (hp.mul (r := ∞) hp).integrable le_top
  have ic : Integrable (fun x => (f x-p x)*p x) sphereProbability := (hm.mul (r := ∞) hp).integrable le_top
  have orth : (∫ x, (f x-p x)*p x ∂sphereProbability) = 0 := dipoleProjection_orthogonal hf u
  have eq (x) : f x^2 = ((f x-p x)^2+p x^2) + 2*((f x-p x)*p x) := by ring
  change (∫ x, (f x-p x)^2 ∂sphereProbability) + (∫ x, p x^2 ∂sphereProbability) = _
  simp_rw [eq]
  rw [integral_add (f := fun x => (f x-p x)^2+p x^2) (g := fun x => 2*((f x-p x)*p x)) (im.add ip) (ic.const_mul 2), integral_add im ip, integral_const_mul, orth]; ring

theorem shellForm_mean_zero_dipole_add {t : ℝ} (ht : 0 < t) (h₁ : t < 1)
    {f g : UnitSphere3 → ℝ} (hf : MemLp f ∞ sphereProbability) (hg : MemLp g ∞ sphereProbability)
    (_fz : (∫ x, f x ∂sphereProbability) = 0) (gz : (∫ x, g x ∂sphereProbability) = 0) :
    2*shellForm (unitShellKernel t) f g ≤ t/3*((∫ x, f x^2 ∂sphereProbability)+(∫ x, g x^2 ∂sphereProbability)) := by
  let K := unitShellKernel t
  have ck : Continuous K := unitShellKernel_continuous ht h₁
  have ks (x y : UnitSphere3) : K (x,y) = K (y,x) := by simp [K,unitShellKernel,real_inner_comm x.val y.val]
  obtain ⟨a,b, bound⟩ := shell_affine_residual_bound ht h₁
  let A := fun p : SpherePair => a+b*⟪p.2.val,p.1.val⟫_ℝ
  let H := K-A
  have cA : Continuous A := by dsimp [A]; fun_prop
  have ch : Continuous H := ck.sub cA
  have hs (x y : UnitSphere3) : H (x,y) = H (y,x) := by simp [H,A,ks x y,real_inner_comm x.val y.val]
  have row (w : UnitSphere3) : (∫ η, |H (w,η)| ∂sphereProbability) ≤ t/3 := by
    rw [show (fun η => |H (w,η)|) = (fun η : UnitSphere3 => |kz t ⟪η.val,w.val⟫_ℝ - (a+b*⟪η.val,w.val⟫_ℝ)|) from rfl,
      sphereProbability_integral_zonal w (f := fun z => |kz t z-(a+b*z)|) (by unfold kz; fun_prop)]
    exact bound
  let P := dipoleProjection f
  let Q := dipoleProjection g
  let F := f-P
  let G := g-Q
  have hP : BoundedShell P := shellLinear_memLp_top _
  have hQ : BoundedShell Q := shellLinear_memLp_top _
  have hF : BoundedShell F := hf.sub hP
  have hG : BoundedShell G := hg.sub hQ
  have g0 : (∫ η, G η ∂sphereProbability) = 0 := by
    rw [show G = g-Q from rfl]; simp only [Pi.sub_apply]; rw [integral_sub (hg.integrable le_top) (hQ.integrable le_top),
      gz, show (∫ η, Q η ∂sphereProbability) = 0 from sphereLinear_mean _]; norm_num
  have geom (w : UnitSphere3) : (∫ η, A (w,η)*G η ∂sphereProbability) = 0 := by
    have hi : Integrable (fun η : UnitSphere3 => ⟪η.val,w.val⟫_ℝ * G η) sphereProbability := ((shellLinear_memLp_top w.val).mul (r := ∞) hG).integrable le_top
    have orth := dipoleProjection_orthogonal hg w.val
    dsimp only [A]
    simp_rw [add_mul, mul_assoc]
    rw [integral_add ((hG.integrable le_top).const_mul a) (hi.const_mul b), integral_const_mul, integral_const_mul,g0]
    have zg : (∫ η : UnitSphere3, ⟪η.val,w.val⟫_ℝ * G η ∂sphereProbability) = 0 := by
      simp_rw [mul_comm _ (G _)]
      exact (show (∫ η, G η*shellLinear w.val η ∂sphereProbability)=0 from orth)
    rw [zg]; ring
  have eH : shellForm H F G = shellForm K F G := by
    have zA : shellForm A F G = 0 := by
      unfold shellForm
      rw [integral_prod _ (shellForm_integrable cA hF hG)]
      simp_rw [mul_left_comm (A _) (F _), integral_const_mul, geom, mul_zero, integral_zero]
    unfold shellForm at zA ⊢
    simp only [H,Pi.sub_apply,sub_mul]
    rw [integral_sub (shellForm_integrable ck hF hG) (shellForm_integrable cA hF hG), zA, sub_zero]
  have main := shellForm_schur_add ch hs row hF hG
  rw [eH, form_sub ck hF hg hQ, shellForm_symmetric ks F g, form_sub ck hg hf hP,
    shellForm_symmetric ks g f] at main
  have fq : shellForm K F Q = 0 := by
    have l : shellForm K F Q = t/3*(∫ w, F w*Q w ∂sphereProbability) := form_linear ht h₁ hF _
    rw [l, show (∫ w, F w*Q w ∂sphereProbability) = 0 from dipoleProjection_orthogonal hf _]; ring
  have gp : shellForm K g P = t/3*(∫ w, g w*P w ∂sphereProbability) := form_linear ht h₁ hg _
  rw [fq, sub_zero, gp] at main
  have glin : (∫ ω, g ω*P ω ∂sphereProbability) = ∫ ω, Q ω*P ω ∂sphereProbability := by
    have z := dipoleProjection_orthogonal hg ((3:ℝ) • ∫ η : UnitSphere3, f η • η.val ∂sphereProbability)
    change (∫ ω, (g ω-Q ω)*P ω ∂sphereProbability) = 0 at z
    simp only [sub_mul] at z
    rw [integral_sub (f := fun x => g x*P x) (g := fun x => Q x*P x) ((hg.mul (r := ∞) hP).integrable le_top) ((hQ.mul (r := ∞) hP).integrable le_top)] at z
    linarith
  have xy : 2*(∫ ω, Q ω*P ω ∂sphereProbability) ≤ (∫ ω, P ω^2 ∂sphereProbability)+(∫ ω, Q ω^2 ∂sphereProbability) := by
    have ip : Integrable (fun ω => P ω^2) sphereProbability := by simp only [sq]; exact (hP.mul (r := ∞) hP).integrable le_top
    have iq : Integrable (fun ω => Q ω^2) sphereProbability := by simp only [sq]; exact (hQ.mul (r := ∞) hQ).integrable le_top
    rw [← integral_const_mul, ← integral_add ip iq]
    exact integral_mono (((hQ.mul (r := ∞) hP).integrable le_top).const_mul 2) (ip.add iq) (fun x => by dsimp; nlinarith [sq_nonneg (P x-Q x)])
  change 2*(shellForm K f g-t/3*(∫ ω, g ω*P ω ∂sphereProbability)) ≤ _ at main
  rw [glin] at main
  have ef := projection_energy hf
  have eg := projection_energy hg
  change (∫ x, F x^2 ∂sphereProbability) + (∫ x, P x^2 ∂sphereProbability) = _ at ef
  change (∫ x, G x^2 ∂sphereProbability) + (∫ x, Q x^2 ∂sphereProbability) = _ at eg
  rw [← ef, ← eg]
  linarith only [main, mul_le_mul_of_nonneg_left xy (by positivity : 0 ≤ t/3)]

private theorem kernel_mean {t : ℝ} (ht : 0 < t) (h₁ : t < 1) (w : UnitSphere3) :
    (∫ η, unitShellKernel t (w,η) ∂sphereProbability) = 1 := by
  have h := (shellAverage_monopole_dipole 1 t ht h₁).1
  change (∫ η : UnitSphere3, kz t ⟪η.val,w.val⟫_ℝ ∂sphereProbability) = 1
  rw [sphereProbability_integral_zonal w (f := kz t) (by unfold kz; fun_prop)]
  simpa [kz,shellAverage] using h

private theorem form_const {t : ℝ} (ht : 0 < t) (h₁ : t < 1)
    {f : UnitSphere3 → ℝ} (hf : BoundedShell f) (c : ℝ) :
    shellForm (unitShellKernel t) f (fun _ => c) = (∫ η, f η ∂sphereProbability)*c := by
  unfold shellForm
  rw [integral_prod _ (shellForm_integrable (unitShellKernel_continuous ht h₁) hf (memLp_const c))]
  simp_rw [integral_mul_const, kernel_mean ht h₁, one_mul, integral_mul_const]

/-- For bounded representatives, the zero-mean shell operator has the sharp
dipole bound. The scale factor is for unit outer radius and uniform solid angle. -/
theorem shellForm_mean_zero_dipole {t : ℝ} (ht : 0 < t) (h₁ : t < 1)
    {f g : UnitSphere3 → ℝ} (hf : MemLp f ∞ sphereProbability) (hg : MemLp g ∞ sphereProbability)
    (fz : (∫ x, f x ∂sphereProbability) = 0) (gz : (∫ x, g x ∂sphereProbability) = 0) :
    |shellForm (unitShellKernel t) f g| ≤
      t/3 * √(∫ x, f x^2 ∂sphereProbability) * √(∫ x, g x^2 ∂sphereProbability) := by
  let A := ∫ x, f x^2 ∂sphereProbability
  let B := ∫ x, g x^2 ∂sphereProbability
  let J := shellForm (unitShellKernel t) f g
  have ha : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have D : discrim ((t/3)*A) (-2*J) ((t/3)*B) ≤ 0 := by
    apply discrim_le_zero
    intro c
    have h := shellForm_mean_zero_dipole_add ht h₁ (hf.const_mul c) hg (by rw [integral_const_mul, fz, mul_zero]) gz
    have eq : shellForm (unitShellKernel t) (fun x => c*f x) g = c*J := by
      dsimp only [J, shellForm]
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun _ => by dsimp; ring)
    rw [eq] at h
    simp only [mul_pow, integral_const_mul] at h
    change 2*(c*J) ≤ t/3*(c^2*A+B) at h
    linarith only [h]
  change |J| ≤ t/3*√A*√B
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, sq_sqrt ha, sq_sqrt hb]
  unfold discrim at D
  linarith only [D]

theorem shellForm_covariance_dipole {t : ℝ} (ht : 0 < t) (h₁ : t < 1)
    {f g : UnitSphere3 → ℝ} (hf : MemLp f ∞ sphereProbability) (hg : MemLp g ∞ sphereProbability) :
    |shellForm (unitShellKernel t) f g - (∫ x, f x ∂sphereProbability)*(∫ x, g x ∂sphereProbability)| ≤
      t/3 * √(∫ x, (f x - ∫ y, f y ∂sphereProbability)^2 ∂sphereProbability) *
        √(∫ x, (g x - ∫ y, g y ∂sphereProbability)^2 ∂sphereProbability) := by
  let m := ∫ x, f x ∂sphereProbability
  let n := ∫ x, g x ∂sphereProbability
  let M := fun _ : UnitSphere3 => m
  let N := fun _ : UnitSphere3 => n
  have hiM : BoundedShell M := memLp_const m
  have hiN : BoundedShell N := memLp_const n
  have zf : (∫ x, (f-M) x ∂sphereProbability) = 0 := by simp only [Pi.sub_apply]; rw [integral_sub (hf.integrable le_top) (hiM.integrable le_top)]; simp [M,m]
  have zg : (∫ x, (g-N) x ∂sphereProbability) = 0 := by simp only [Pi.sub_apply]; rw [integral_sub (hg.integrable le_top) (hiN.integrable le_top)]; simp [N,n]
  have h := shellForm_mean_zero_dipole ht h₁ (hf.sub hiM) (hg.sub hiN) zf zg
  have sym (x y : UnitSphere3) : unitShellKernel t (x,y) = unitShellKernel t (y,x) := by
    simp [unitShellKernel, real_inner_comm x.val y.val]
  rw [form_sub (unitShellKernel_continuous ht h₁) (hf.sub hiM) hg hiN, form_const ht h₁ (hf.sub hiM), zf,
    zero_mul, sub_zero, shellForm_symmetric sym (f-M) g, form_sub (unitShellKernel_continuous ht h₁) hg hf hiM,
    shellForm_symmetric sym g f, form_const ht h₁ hg] at h
  rw [mul_comm _ m] at h
  exact h

end
end PerdewSunFx.N2
