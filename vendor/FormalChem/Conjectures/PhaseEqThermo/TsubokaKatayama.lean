import Conjectures.PhaseEqThermo.Wilson
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PhaseEqThermo
open scoped BigOperators Topology
open Set Filter
noncomputable section

variable {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ} {v x : Fin n → ℝ}

def tkWilsonGmix (Λ : Matrix (Fin n) (Fin n) ℝ) (v x : Fin n → ℝ) :=
  wilsonGmix Λ x + ∑ i, x i * Real.log ((∑ j, x j * v j) / (v i * ∑ j, x j))

def tkWilsonChemPot (Λ : Matrix (Fin n) (Fin n) ℝ) (v x : Fin n → ℝ) (i : Fin n) :=
  wilsonChemPot Λ x i + Real.log ((∑ j, x j * v j) / (v i * ∑ j, x j)) +
    (∑ j, x j) * v i / (∑ j, x j * v j) - 1

theorem tkWilsonGmix_simplex (hx : x ∈ OpenSimplex n) :
    tkWilsonGmix Λ v x = wilsonGmix Λ x + ∑ i, x i * Real.log ((∑ j, x j * v j) / v i) := by
  simp [tkWilsonGmix, hx.2]

theorem tkWilsonGmix_eq_ideal_add_excess (hx : x ∈ OpenSimplex n)
    (hd : ∀ i, 0 < wilsonDenom Λ x i) :
    tkWilsonGmix Λ v x = (∑ i, x i * Real.log (x i)) - (∑ i, x i * Real.log (∑ j, Λ i j * x j)) +
      ∑ i, x i * Real.log (∑ j, (v j / v i) * x j) := by
  rw [tkWilsonGmix_simplex hx, wilsonGmix_eq_ideal_add_excess hx.1 hd, ← sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

theorem tkWilsonGmix_homogeneous {c : ℝ} (hc : 0 < c) :
    tkWilsonGmix Λ v (c • x) = c * tkWilsonGmix Λ v x := by
  have hd i : wilsonDenom Λ (c • x) i = c * wilsonDenom Λ x i := by
    simp only [wilsonDenom, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  simp only [tkWilsonGmix, wilsonGmix, hd, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hc.ne', mul_assoc, ← Finset.mul_sum, ← mul_add]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm (v i) c, mul_div_mul_left _ _ hc.ne']

theorem tkWilsonGmix_equal_volumes {c : ℝ} (hc : 0 < c) (hv : ∀ i, v i = c)
    (hx : x ∈ PosOrthant n) : tkWilsonGmix Λ v x = wilsonGmix Λ x := by
  rw [tkWilsonGmix, add_eq_left]
  apply Finset.sum_eq_zero
  intro i _
  have hs : 0 < ∑ j, x j := Finset.sum_pos' (fun j _ => (hx j).le) ⟨i, Finset.mem_univ _, hx i⟩
  simp [hv, ← Finset.sum_mul, mul_comm c, (mul_pos hs hc).ne']

theorem tkWilsonGmix_strictConvexOn_equal_volumes (hΛ : ∀ i j, 0 < Λ i j)
    {c : ℝ} (hc : 0 < c) (hv : ∀ i, v i = c) :
    StrictConvexOn ℝ (OpenSimplex n) (tkWilsonGmix Λ v) := by
  refine (wilsonGmix_strictConvexOn_openSimplex hΛ).congr ?_
  intro w hw
  exact (tkWilsonGmix_equal_volumes hc hv hw.1).symm

theorem tkWilson_no_phase_split_equal_volumes (hΛ : ∀ i j, 0 < Λ i j)
    {c : ℝ} (hc : 0 < c) (hv : ∀ i, v i = c) {k : ℕ} {α : Fin k → ℝ}
    {phases : Fin k → Fin n → ℝ} {z : Fin n → ℝ} :
    ¬ IsPhaseSplit (tkWilsonGmix Λ v) k α phases z :=
  StrictConvexOn_no_phase_split (tkWilsonGmix_strictConvexOn_equal_volumes hΛ hc hv)

theorem tkWilsonChemPot_equal_volumes {c : ℝ} (hc : 0 < c) (hv : ∀ i, v i = c)
    (hx : x ∈ PosOrthant n) (i : Fin n) : tkWilsonChemPot Λ v x i = wilsonChemPot Λ x i := by
  have hs : 0 < ∑ j, x j := Finset.sum_pos' (fun j _ => (hx j).le) ⟨i, Finset.mem_univ _, hx i⟩
  simp [tkWilsonChemPot, hv, ← Finset.sum_mul, mul_comm c, (mul_pos hs hc).ne']

theorem tkWilson_no_common_tangent_equal_volumes (hΛ : ∀ i j, 0 < Λ i j)
    {c : ℝ} (hc : 0 < c) (hv : ∀ i, v i = c) {y : Fin n → ℝ} :
    ¬ IsCommonTangentEquilibrium (tkWilsonChemPot Λ v) x y := by
  rintro ⟨hx, hy, hne, he, _⟩
  exact hne (wilson_chemPot_injective hΛ hx hy (fun i => by
    simpa only [tkWilsonChemPot_equal_volumes hc hv hx.1, tkWilsonChemPot_equal_volumes hc hv hy.1]
      using he i))

private def amount (w : Fin n → ℝ) := ∑ j, w j
private def volume (v w : Fin n → ℝ) := ∑ j, w j * v j

private theorem amount_pos (hx : x ∈ PosOrthant n) (i : Fin n) : 0 < amount x :=
  Finset.sum_pos' (fun j _ => (hx j).le) ⟨i, Finset.mem_univ _, hx i⟩

private theorem volume_pos (hv : ∀ i, 0 < v i) (hx : x ∈ PosOrthant n) (i : Fin n) :
    0 < volume v x := Finset.sum_pos' (fun j _ => (mul_pos (hx j) (hv j)).le)
      ⟨i, Finset.mem_univ _, mul_pos (hx i) (hv i)⟩

private theorem correction_pair (hv : ∀ i, 0 < v i) (hx : x ∈ PosOrthant n) (w : Fin n → ℝ) :
    ∑ i, w i * (amount x * v i / volume v x - 1) =
    ∑ i, x i * ((volume v w) / volume v x - amount w / amount x) := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl he => simp
  | inr hn =>
    obtain ⟨i⟩ := hn
    have hm := amount_pos hx i
    have hV := volume_pos hv hx i
    have h j : w j * (amount x * v j / volume v x - 1) =
        amount x / volume v x * (w j * v j) - w j := by ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    change amount x / volume v x * volume v w - amount w = amount x * _
    field_simp

theorem tkWilson_euler (hv : ∀ i, 0 < v i) (hx : x ∈ PosOrthant n)
    (hd : ∀ i, 0 < wilsonDenom Λ x i) : ∑ i, x i * tkWilsonChemPot Λ v x i = tkWilsonGmix Λ v x := by
  have he (i : Fin n) : x i * tkWilsonChemPot Λ v x i =
      x i * wilsonChemPot Λ x i + x i * Real.log (volume v x / (v i * amount x)) +
      x i * (amount x * v i / volume v x - 1) := by
    unfold tkWilsonChemPot volume amount; ring
  simp only [he, Finset.sum_add_distrib, wilson_euler hd, correction_pair hv hx]
  rw [show (∑ i, x i * (volume v x / volume v x - amount x / amount x)) = 0 by
    apply Finset.sum_eq_zero
    intro i _
    simp [(volume_pos hv hx i).ne', (amount_pos hx i).ne'], add_zero]
  rfl

theorem tkWilson_hasFDerivAt (hv : ∀ i, 0 < v i) (hx : x ∈ PosOrthant n)
    (hd : ∀ i, 0 < wilsonDenom Λ x i) :
    HasFDerivAt (tkWilsonGmix Λ v) (coordFunctional (tkWilsonChemPot Λ v x)) x := by
  let M := coordFunctional (fun _ : Fin n => (1:ℝ))
  let V := coordFunctional v
  let P (i : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have hM (w : Fin n → ℝ) : M w = amount w := by simp [M, amount]
  have hV (w : Fin n → ℝ) : V w = volume v w := by simp [V, volume, mul_comm]
  have dM : HasFDerivAt amount M x := (funext hM ▸ M.hasFDerivAt : _)
  have dV : HasFDerivAt (volume v) V x := (funext hV ▸ V.hasFDerivAt : _)
  let T (i : Fin n) := x i • ((volume v x)⁻¹ • V - (amount x)⁻¹ • M) +
      (Real.log (volume v x) - Real.log (v i) - Real.log (amount x)) • P i
  have dT i : HasFDerivAt (fun w => w i * Real.log (volume v w / (v i * amount w))) (T i) x := by
    have hs := amount_pos hx i
    have hvol := volume_pos hv hx i
    have H := ((dV.log hvol.ne').sub_const (Real.log (v i))).sub (dM.log hs.ne')
    apply ((hasFDerivAt_apply (𝕜 := ℝ) i x).mul H).congr_of_eventuallyEq
    filter_upwards [dV.continuousAt.eventually_ne hvol.ne', dM.continuousAt.eventually_ne hs.ne']
      with w hwV hwM
    simp only [Pi.mul_apply, Pi.sub_apply, Real.log_div hwV (mul_ne_zero (hv i).ne' hwM),
      Real.log_mul (hv i).ne' hwM]
    ring
  have deriv := (wilson_hasFDerivAt hx hd).add
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => dT i))
  suffices he : coordFunctional (wilsonChemPot Λ x) + ∑ i, T i =
      coordFunctional (tkWilsonChemPot Λ v x) by rwa [he] at deriv
  ext w
  simp only [add_apply, sum_apply, T, smul_apply, sub_apply, smul_eq_mul, P,
    ContinuousLinearMap.proj_apply, hV, hM, coordFunctional_apply]
  have he i : tkWilsonChemPot Λ v x i * w i = wilsonChemPot Λ x i * w i +
      Real.log (volume v x / (v i * amount x)) * w i +
      w i * (amount x * v i / volume v x - 1) := by
    unfold tkWilsonChemPot volume amount; ring
  simp only [he, Finset.sum_add_distrib, correction_pair hv hx]
  rw [add_assoc, add_right_inj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (volume_pos hv hx i).ne' (mul_pos (hv i) (amount_pos hx i)).ne',
    Real.log_mul (hv i).ne' (amount_pos hx i).ne']
  ring

/-- Symmetric binary interaction parameters and unequal pure-component volumes. -/
def tkBinaryLambda : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1/64; 1/64, 1]
def tkBinaryVolumes : Fin 2 → ℝ := ![1,8]
def binaryComposition (t : ℝ) : Fin 2 → ℝ := ![t,1-t]

private abbrev energy := tkWilsonGmix tkBinaryLambda tkBinaryVolumes
private abbrev potential := tkWilsonChemPot tkBinaryLambda tkBinaryVolumes
private def phi (t : ℝ) := energy (binaryComposition t)

private theorem binary_mem {t : ℝ} (ht : t ∈ Ioo 0 1) : binaryComposition t ∈ OpenSimplex 2 := by
  constructor
  · intro i; fin_cases i <;> simp [binaryComposition, ht.1, sub_pos.mpr ht.2]
  · simp [binaryComposition, Fin.sum_univ_two]

private def d₀ (t : ℝ) := t + (1-t)/64
private def d₁ (t : ℝ) := t/64 + (1-t)
private def vol (t : ℝ) := t + (1-t)*8

private theorem binary_pos {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < d₀ t ∧ 0 < d₁ t ∧ 0 < vol t := by
  obtain ⟨h0,h1⟩ := ht
  unfold d₀ d₁ vol
  exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h1]⟩

private theorem phi_formula (t : ℝ) : phi t =
    t * Real.log (t / d₀ t) + (1-t) * Real.log ((1-t) / d₁ t) +
    (t * Real.log (vol t) + (1-t) * Real.log (vol t / 8)) := by
  simp [phi, energy, tkWilsonGmix, wilsonGmix, wilsonDenom, tkBinaryLambda, tkBinaryVolumes,
    binaryComposition, Fin.sum_univ_two, d₀, d₁, vol, div_eq_mul_inv, mul_comm, add_comm]

private def a₀ (t : ℝ) := t / d₀ t * vol t
private def a₁ (t : ℝ) := (1-t) / d₁ t * (vol t / 8)

private theorem phi_log_product {t : ℝ} {m k : ℕ} (ht : t ∈ Ioo 0 1)
    (hm : 4*t = m) (hk : 4*(1-t) = k) :
    4 * phi t = Real.log ((a₀ t)^m * (a₁ t)^k) := by
  obtain ⟨hd0,hd1,hv⟩ := binary_pos (Ioo_subset_Icc_self ht)
  have h0 := div_pos ht.1 hd0
  have h1 := div_pos (sub_pos.mpr ht.2) hd1
  have h8 : 0 < vol t / 8 := by positivity
  unfold a₀ a₁
  rw [phi_formula, Real.log_mul (pow_pos (mul_pos h0 hv) m).ne' (pow_pos (mul_pos h1 h8) k).ne',
    Real.log_pow, Real.log_pow, Real.log_mul h0.ne' hv.ne', Real.log_mul h1.ne' h8.ne',
    ← hm, ← hk]
  ring

theorem tkWilson_binary_midpoint_violation :
    tkWilsonGmix tkBinaryLambda tkBinaryVolumes (binaryComposition (1/4)) +
    tkWilsonGmix tkBinaryLambda tkBinaryVolumes (binaryComposition (3/4)) <
      2 * tkWilsonGmix tkBinaryLambda tkBinaryVolumes (binaryComposition (1/2)) := by
  have L := phi_log_product (m := 1) (k := 3) (t := 1/4) (by constructor <;> norm_num)
    (by norm_num) (by norm_num)
  have R := phi_log_product (m := 3) (k := 1) (t := 3/4) (by constructor <;> norm_num)
    (by norm_num) (by norm_num)
  have M := phi_log_product (m := 2) (k := 2) (t := 1/2) (by constructor <;> norm_num)
    (by norm_num) (by norm_num)
  norm_num [a₀,a₁,d₀,d₁,vol] at L R M
  change phi _ + phi _ < 2 * phi _
  suffices H : 4 * phi (1/4) + 4 * phi (3/4) < 4 * phi (1/2) + 4 * phi (1/2) by linarith
  rw [L, R, M, ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
  apply Real.log_lt_log <;> norm_num

theorem tkWilson_binary_not_convex : ¬ ConvexOn ℝ (OpenSimplex 2)
    (tkWilsonGmix tkBinaryLambda tkBinaryVolumes) := by
  intro hc
  have J := hc.2
  have h := J (binary_mem (t := 1/4) (by constructor <;> norm_num))
    (binary_mem (t := 3/4) (by constructor <;> norm_num))
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have he : (1/2 : ℝ) • binaryComposition (1/4) + (1/2 : ℝ) • binaryComposition (3/4) =
      binaryComposition (1/2) := by ext i; fin_cases i <;> norm_num [binaryComposition]
  rw [he] at h
  simp only [smul_eq_mul] at h
  linarith [tkWilson_binary_midpoint_violation]

private theorem potential_mid :
    potential (binaryComposition (1/2)) 0 = Real.log (a₀ (1/2)) - 7/9 ∧
    potential (binaryComposition (1/2)) 1 = Real.log (a₁ (1/2)) + 7/9 := by
  unfold a₀ a₁
  rw [Real.log_mul (by norm_num [d₀]) (by norm_num [vol]),
      Real.log_mul (by norm_num [d₁]) (by norm_num [vol])]
  constructor <;> norm_num [potential, tkWilsonChemPot, wilsonChemPot, wilsonDenom, tkBinaryLambda,
    tkBinaryVolumes, binaryComposition, Fin.sum_univ_two, d₀, d₁, vol] <;> ring

private theorem binary_euler {t : ℝ} (ht : t ∈ Ioo 0 1) :
    phi t = t * potential (binaryComposition t) 0 + (1-t) * potential (binaryComposition t) 1 := by
  have hv (i : Fin 2) : 0 < tkBinaryVolumes i := by fin_cases i <;> norm_num [tkBinaryVolumes]
  have hp (i j : Fin 2) : 0 < tkBinaryLambda i j := by fin_cases i <;> fin_cases j <;> norm_num [tkBinaryLambda]
  have e := tkWilson_euler hv (binary_mem ht).1
    (wilsonDenom_pos (fun i j => (hp i j).le) (fun i => ⟨i,hp i i⟩) (binary_mem ht).1)
  simpa only [phi, energy, potential, Fin.sum_univ_two, binaryComposition, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using e.symm

theorem tkWilson_binary_negative_tpd :
    binaryComposition (3/4) ∈ OpenSimplex 2 ∧ binaryComposition (1/2) ∈ OpenSimplex 2 ∧
    tpdFromChemPot (tkWilsonChemPot tkBinaryLambda tkBinaryVolumes)
      (binaryComposition (3/4)) (binaryComposition (1/2)) < 0 := by
  change _ ∧ _ ∧ tpdFromChemPot potential _ _ < 0
  have hx : (3/4 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hz : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  refine ⟨binary_mem hx, binary_mem hz, ?_⟩
  have h := phi_log_product (m := 3) (k := 1) hx (by norm_num) (by norm_num)
  have he := binary_euler hx
  have hmid : 3 * Real.log (a₀ (1/2)) + Real.log (a₁ (1/2)) =
      Real.log ((a₀ (1/2))^3 * a₁ (1/2)) := by
    rw [Real.log_mul (by norm_num [a₀,d₀,vol]) (by norm_num [a₁,d₁,vol]), Real.log_pow]; norm_num
  have hlog : Real.log ((a₀ (3/4))^3 * (a₁ (3/4))^1) -
      Real.log ((a₀ (1/2))^3 * a₁ (1/2)) < -(14/9 : ℝ) := by
    rw [← Real.log_div (by norm_num [a₀,a₁,d₀,d₁,vol]) (by norm_num [a₀,a₁,d₀,d₁,vol])]
    have hb : Real.log (((a₀ (3/4))^3 * (a₁ (3/4))^1) / ((a₀ (1/2))^3 * a₁ (1/2))) <
        Real.log ((4/5 : ℝ)^8) := by apply Real.log_lt_log <;> norm_num [a₀,a₁,d₀,d₁,vol]
    rw [Real.log_pow] at hb
    linarith [Real.log_le_sub_one_of_pos (show 0 < (4/5 : ℝ) by norm_num)]
  rw [tpdFromChemPot, Fin.sum_univ_two, potential_mid.1, potential_mid.2]
  change 3/4 * (_ - _) + (1-3/4) * (_ - _) < 0
  linarith

/-- Tilting a nonconvex binary free energy until the minima on both sides agree. -/
private theorem two_minima {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hgap : f (1/4) + f (3/4) < 2*f (1/2)) :
    ∃ s a b : ℝ, a ∈ Icc 0 (1/2) ∧ b ∈ Icc (1/2) 1 ∧ a < b ∧
      f a - s*a = f b - s*b ∧ ∀ t ∈ Icc 0 1, f a - s*a ≤ f t - s*t := by
  let F (t : ℝ) := f (projIcc 0 1 (by norm_num) t)
  have hF : Continuous F := hf.domRestrict.comp continuous_projIcc
  have hFe {t : ℝ} (ht : t ∈ Icc 0 1) : F t = f t := by simp [F, projIcc_of_mem _ ht]
  let h (s t : ℝ) := F t - s*t
  have hc : Continuous ↿h := (hF.comp continuous_snd).sub (continuous_fst.mul continuous_snd)
  have hc' s : Continuous (h s) := hF.sub (continuous_const.mul continuous_id)
  let L := Icc (0:ℝ) (1/2)
  let R := Icc (1/2:ℝ) 1
  let Δ (s : ℝ) := sInf (h s '' L) - sInf (h s '' R)
  have hΔ : Continuous Δ := (isCompact_Icc.continuous_sInf hc).sub (isCompact_Icc.continuous_sInf hc)
  have left (s : ℝ) := isCompact_Icc.exists_sInf_image_eq_and_le
    (s := L) (nonempty_Icc.mpr (by norm_num)) (hc' s).continuousOn
  have right (s : ℝ) := isCompact_Icc.exists_sInf_image_eq_and_le
    (s := R) (nonempty_Icc.mpr (by norm_num)) (hc' s).continuousOn
  obtain ⟨k, _, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc (0:ℝ) 1)
    (nonempty_Icc.mpr (by norm_num)) hF.continuousOn
  let S := 2*(|F 0 - F k| + |F 1 - F k| + 1)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have h0 : F 0 ≤ F k + S/2 := by dsimp [S]; linarith [le_abs_self (F 0-F k), abs_nonneg (F 1-F k)]
  have h1 : F 1 ≤ F k + S/2 := by dsimp [S]; linarith [le_abs_self (F 1-F k), abs_nonneg (F 0-F k)]
  have neg : Δ (-S) ≤ 0 := by
    obtain ⟨a, _, ha, hla⟩ := left (-S)
    obtain ⟨b, hb, hb', _⟩ := right (-S)
    have hz := hla 0 (by constructor <;> norm_num)
    have hk : F k ≤ F b := hmin (show b ∈ Icc 0 1 from ⟨le_trans (by norm_num) hb.1, hb.2⟩)
    dsimp [Δ]; rw [ha,hb']; dsimp [h] at hz ⊢
    nlinarith [mul_nonneg hS (sub_nonneg.mpr hb.1)]
  have pos : 0 ≤ Δ S := by
    obtain ⟨a, ha, ha', _⟩ := left S
    obtain ⟨b, _, hb, hrb⟩ := right S
    have hz := hrb 1 (by constructor <;> norm_num)
    have hk : F k ≤ F a := hmin (show a ∈ Icc 0 1 from ⟨ha.1, le_trans ha.2 (by norm_num)⟩)
    dsimp [Δ]; rw [ha',hb]; dsimp [h] at hz ⊢
    nlinarith [mul_nonneg hS (sub_nonneg.mpr ha.2)]
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (show -S ≤ S by linarith) hΔ.continuousOn
    (show (0:ℝ) ∈ Icc (Δ (-S)) (Δ S) from ⟨neg,pos⟩)
  obtain ⟨a, ha, ha', hla⟩ := left s
  obtain ⟨b, hb, hb', hrb⟩ := right s
  have he : h s a = h s b := by simpa [Δ, ha', hb', sub_eq_zero] using hs
  have hall t (ht : t ∈ Icc 0 1) : h s a ≤ h s t := by
    by_cases hh : t ≤ 1/2
    · exact hla t ⟨ht.1,hh⟩
    · rw [he]; exact hrb t ⟨le_of_not_ge hh,ht.2⟩
  have ha0 : a ∈ Icc 0 1 := ⟨ha.1, le_trans ha.2 (by norm_num)⟩
  have hb0 : b ∈ Icc 0 1 := ⟨le_trans (by norm_num) hb.1,hb.2⟩
  have hlt : a < b := by
    apply lt_of_le_of_ne (ha.2.trans hb.1)
    rintro rfl
    have hm := le_antisymm ha.2 hb.1
    have hl := hall (1/4) (by constructor <;> norm_num)
    have hr := hall (3/4) (by constructor <;> norm_num)
    simp only [hm, h, hFe (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num),
      hFe (show (1/4:ℝ) ∈ Icc 0 1 by constructor <;> norm_num),
      hFe (show (3/4:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)] at hl hr
    linarith
  refine ⟨s,a,b,ha,hb,hlt,?_,fun t ht => ?_⟩
  · simpa only [h,hFe ha0,hFe hb0] using he
  · simpa only [h,hFe ha0,hFe ht] using hall t ht

private def regularPart (t : ℝ) := -t * Real.log (d₀ t) - (1-t) * Real.log (d₁ t) +
    (t * Real.log (vol t) + (1-t) * Real.log (vol t / 8))

private theorem regular_diff {t : ℝ} (ht : t ∈ Icc 0 1) : DifferentiableAt ℝ regularPart t := by
  obtain ⟨h0,h1,hv⟩ := binary_pos ht
  have d0 : DifferentiableAt ℝ d₀ t := by unfold d₀; fun_prop
  have d1 : DifferentiableAt ℝ d₁ t := by unfold d₁; fun_prop
  have dv : DifferentiableAt ℝ vol t := by unfold vol; fun_prop
  unfold regularPart
  fun_prop (disch := first | exact h0.ne' | exact h1.ne' | exact hv.ne' | positivity)

private theorem phi_split {t : ℝ} (ht : t ∈ Icc 0 1) :
    phi t = t * Real.log t + (1-t) * Real.log (1-t) + regularPart t := by
  have split (u a : ℝ) (ha : 0 < a) : u * Real.log (u/a) = u * Real.log u - u * Real.log a := by
    by_cases hu : u = 0
    · simp [hu]
    · rw [Real.log_div hu ha.ne']; ring
  rw [phi_formula, split _ _ (binary_pos ht).1, split _ _ (binary_pos ht).2.1]
  unfold regularPart
  ring

private theorem phi_continuous : ContinuousOn phi (Icc 0 1) := by
  have h := Real.continuous_mul_log.add (Real.continuous_mul_log.comp
    (show Continuous (fun t : ℝ => 1 - t) by fun_prop))
  exact (h.continuousOn.add (fun t ht => (regular_diff ht).continuousAt.continuousWithinAt)).congr
    (fun _ ht => phi_split ht)

private theorem entropy_endpoint {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) :
    ∃ t ∈ Ioo (0:ℝ) 1, t * Real.log t + g t < g 0 := by
  let d := deriv g 0
  have hs := (hg.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (Iio_mem_nhds (show d < d + 1 by linarith))
  have hl := Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-(d+1)))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht', hlog, hsl⟩ := (hpos.and (hsmall.and (hl.and hs))).exists
  change slope g 0 t < d+1 at hsl
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht] at hsl
  exact ⟨t,⟨ht,ht'⟩,by nlinarith [mul_lt_mul_of_pos_left hlog ht]⟩

private theorem interior_min {s a : ℝ} (ha : a ∈ Icc 0 1)
    (hmin : ∀ t ∈ Icc 0 1, phi a - s*a ≤ phi t - s*t) : a ∈ Ioo 0 1 := by
  have h1 : DifferentiableAt ℝ (fun t : ℝ => (1-t) * Real.log (1-t)) 0 := by
    fun_prop (disch := norm_num)
  have hzero : (0:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hone : (1:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  constructor
  · apply lt_of_le_of_ne ha.1
    rintro rfl
    let g (t : ℝ) := (1-t) * Real.log (1-t) + regularPart t - s*t
    have hg : DifferentiableAt ℝ g 0 := (h1.add (regular_diff hzero)).sub (by fun_prop)
    obtain ⟨t, ht, hglt⟩ := entropy_endpoint hg
    have ht' := Ioo_subset_Icc_self ht
    have hh := hmin t ht'
    rw [phi_split ht', phi_split hzero] at hh
    dsimp [g] at hglt
    linarith
  · apply lt_of_le_of_ne ha.2
    rintro rfl
    let g (t : ℝ) := (1-t) * Real.log (1-t) + regularPart (1-t) - s*(1-t)
    have hr : DifferentiableAt ℝ (fun t : ℝ => regularPart (1-t)) 0 :=
      (show DifferentiableAt ℝ regularPart (1-0) by simpa using regular_diff hone).comp 0 (by fun_prop)
    have hg : DifferentiableAt ℝ g 0 := (h1.add hr).sub (by fun_prop)
    obtain ⟨t, ht, hglt⟩ := entropy_endpoint hg
    have ht' : 1-t ∈ Icc 0 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hh := hmin (1-t) ht'
    rw [phi_split ht', phi_split hone] at hh
    dsimp [g] at hglt
    simp only [sub_sub_cancel, sub_self, sub_zero, zero_mul, Real.log_one, mul_zero, add_zero,
      zero_add, mul_one] at hglt hh
    linarith

private theorem phi_deriv {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt phi (potential (binaryComposition t) 0 - potential (binaryComposition t) 1) t := by
  have hv (i : Fin 2) : 0 < tkBinaryVolumes i := by fin_cases i <;> norm_num [tkBinaryVolumes]
  have hp (i j : Fin 2) : 0 < tkBinaryLambda i j := by fin_cases i <;> fin_cases j <;> norm_num [tkBinaryLambda]
  have d := tkWilson_hasFDerivAt hv (binary_mem ht).1
    (wilsonDenom_pos (fun i j => (hp i j).le) (fun i => ⟨i,hp i i⟩) (binary_mem ht).1)
  have dc : HasDerivAt binaryComposition (![(1:ℝ),-1]) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id t
    · exact (hasDerivAt_id t).const_sub 1
  change HasDerivAt (energy ∘ binaryComposition) _ t
  simpa only [coordFunctional_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, mul_one, mul_neg_one, ← sub_eq_add_neg, phi, energy, potential, Function.comp_def]
    using d.comp_hasDerivAt t dc

theorem tkWilson_binary_common_tangent :
    ∃ xα xβ : Fin 2 → ℝ, IsCommonTangentEquilibrium
      (tkWilsonChemPot tkBinaryLambda tkBinaryVolumes) xα xβ := by
  obtain ⟨s,a,b,ha,hb,hab,he,hmin⟩ := two_minima phi_continuous tkWilson_binary_midpoint_violation
  have ha' : a ∈ Icc 0 1 := ⟨ha.1, le_trans ha.2 (by norm_num)⟩
  have hb' : b ∈ Icc 0 1 := ⟨le_trans (by norm_num) hb.1,hb.2⟩
  have hmin' t (ht : t ∈ Icc 0 1) := he ▸ hmin t ht
  have hia := interior_min ha' hmin
  have hib := interior_min hb' hmin'
  let μ t := potential (binaryComposition t)
  have stationary (r : ℝ) (hr : r ∈ Ioo 0 1)
      (hm : ∀ t ∈ Icc 0 1, phi r - s*r ≤ phi t - s*t) : μ r 0 - μ r 1 = s := by
    have hm' : IsMinOn (fun t => phi t - s*t) (Icc 0 1) r := hm
    have localMin := hm'.isLocalMin (Icc_mem_nhds hr.1 hr.2)
    have d := localMin.hasDerivAt_eq_zero ((phi_deriv hr).sub ((hasDerivAt_id r).const_mul s))
    simpa only [mul_one, sub_eq_zero] using d
  have da := stationary a hia hmin
  have db := stationary b hib hmin'
  have intercept (r : ℝ) (hr : r ∈ Ioo 0 1) (dr : μ r 0 - μ r 1 = s) :
      phi r - s*r = μ r 1 := by
    rw [binary_euler hr, ← dr]; change _ * μ r 0 + _ * μ r 1 - _ = _; ring
  have hμ : μ a 1 = μ b 1 := (intercept a hia da).symm.trans (he.trans (intercept b hib db))
  refine ⟨binaryComposition a, binaryComposition b, binary_mem hia, binary_mem hib, ?_, ?_, ?_⟩
  · intro e; exact hab.ne (congrFun e 0)
  · intro i; fin_cases i
    · change μ a 0 = μ b 0; linarith
    · exact hμ
  · intro w hw
    have hn := hw.2
    rw [Fin.sum_univ_two] at hn
    have ht : w 0 ∈ Ioo 0 1 := ⟨hw.1 0,by linarith [hw.1 1]⟩
    have ew : w = binaryComposition (w 0) := by
      ext i; fin_cases i
      · rfl
      · change w 1 = 1 - w 0; linarith
    let t := w 0
    have et : phi t = t * μ t 0 + (1-t) * μ t 1 := binary_euler ht
    have H := hmin t (Ioo_subset_Icc_self ht)
    rw [intercept a hia da, ← da] at H
    conv => rhs; rw [ew]
    rw [tpdFromChemPot, Fin.sum_univ_two]
    change 0 ≤ t * (μ t 0 - μ a 0) + (1-t) * (μ t 1 - μ a 1)
    linarith only [H,et]

end
end PhaseEqThermo
