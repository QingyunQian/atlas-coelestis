import Mathlib
import Papers.FrumkinMultistationarity.Defs

namespace Papers.FrumkinMultistationarity.Monostability

open Set Filter Matrix ChemPaperLib.SurfaceAndCatalysis ChemPaperLib.Dynamics
open scoped BigOperators Topology Matrix

noncomputable section

/-! ## Existence, boundary variations and stationarity -/

section

variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℝ
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def ent (x : ℝ) := x * Real.log x
def smoothPart (G : M n) (b x : V n) := (x ⬝ᵥ (G *ᵥ x)) / 2 - b ⬝ᵥ x
def F (G : M n) (b x : V n) :=
  (∑ k, ent (withVacancy x k)) + smoothPart G b x

theorem closedCompact (ι : Type*) [Fintype ι] :
    IsCompact {p | ClosedSimplex ι p} := by
  have hc : IsClosed {p | ClosedSimplex ι p} := by
    change IsClosed ({p : ι → ℝ | ∀ i, 0 ≤ p i} ∩ {p | ∑ i, p i = 1})
    apply IsClosed.inter _ (isClosed_eq (by fun_prop) continuous_const)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset hc
  intro p hp
  refine ⟨hp.1,fun i => ?_⟩
  exact (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hp.1 j) (Finset.mem_univ i)).trans_eq hp.2

theorem redCompact : IsCompact {x : V n | ReducedClosedSimplex x} := by
  have he : {x : V n | ReducedClosedSimplex x} =
      dropVacancy '' {p | ClosedSimplex (Option (Fin n)) p} := by
    ext x
    constructor
    · intro hx
      exact ⟨withVacancy x, (withVacancy_closed_iff x).2 hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      apply (withVacancy_closed_iff _).1
      rwa [withVacancy_dropVacancy hp.2]
  rw [he]
  exact (closedCompact _).image (by unfold dropVacancy; fun_prop)

theorem continuousF (G : M n) (b : V n) : Continuous (F G b) := by
  unfold F smoothPart
  apply Continuous.fun_add
  · apply continuous_finsetSum
    intro k _
    apply Real.continuous_mul_log.comp
    cases k <;> simp [withVacancy, vacancy] <;> fun_prop
  · unfold Matrix.mulVec dotProduct
    fun_prop

theorem exists_closed_min (G : M n) (b : V n) :
    ∃ x, ReducedClosedSimplex x ∧ ∀ y, ReducedClosedSimplex y → F G b x ≤ F G b y := by
  exact redCompact.exists_isMinOn ⟨0, by simp [ReducedClosedSimplex, vacancy]⟩
    (continuousF G b).continuousOn

def line (x v : V n) (t : ℝ) : V n := x + t • v
def liftDir (v : V n) (k : Option (Fin n)) : ℝ := k.elim (-∑ i, v i) v

theorem lift_line (x v : V n) (t : ℝ) (k : Option (Fin n)) :
    withVacancy (line x v t) k = withVacancy x k + t * liftDir v k := by
  cases k <;> simp [withVacancy, line, vacancy, liftDir, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem smoothLine (G : M n) (hG : G.transpose = G) (b x v : V n) (t : ℝ) :
    smoothPart G b (line x v t) = smoothPart G b x +
    t * (v ⬝ᵥ (G *ᵥ x) - b ⬝ᵥ v) + t^2 * (v ⬝ᵥ (G *ᵥ v)) / 2 := by
  have hs : x ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ x) := by
    rw [dotProduct_mulVec, ← hG, vecMul_transpose, dotProduct_comm]
    rw [hG]
  simp only [smoothPart, line, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hs]
  ring

theorem openReduced : IsOpen {x : V n | ReducedOpenSimplex x} := by
  change IsOpen ({x : V n | ∀ i, 0 < x i} ∩ {x | 0 < vacancy x})
  apply IsOpen.inter
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  · exact isOpen_lt continuous_const (by unfold vacancy; fun_prop)

theorem interiorLine {x : V n} (hx : ReducedOpenSimplex x) (v : V n) :
    ∀ᶠ t : ℝ in 𝓝 0, ReducedOpenSimplex (line x v t) := by
  have h : Continuous (line x v) := by unfold line; fun_prop
  apply h.continuousAt (openReduced.mem_nhds _)
  simpa [line] using hx

theorem slope_ent_zero {R : ℝ → ℝ} (hR : DifferentiableAt ℝ R 0) :
    Tendsto (slope (fun t => ent t + R t) 0) (𝓝[>] 0) atBot := by
  apply (Real.tendsto_log_nhdsGT_zero.atBot_add
    (hasDerivAt_iff_tendsto_slope_left_right.mp hR.hasDerivAt).2).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [slope_def_field, ent, add_sub_assoc]
  field_simp [ne_of_gt (show 0 < t from ht)]

theorem minimum_interior (G : M n) (b x : V n) (hx : ReducedClosedSimplex x)
    (hm : ∀ y, ReducedClosedSimplex y → F G b x ≤ F G b y) : ReducedOpenSimplex x := by
  classical
  let p := withVacancy x
  have hp : ClosedSimplex _ p := (withVacancy_closed_iff _).2 hx
  apply (withVacancy_open_iff _).1
  refine ⟨fun k => ?_, hp.2⟩
  by_contra! hk
  have hz : p k = 0 := le_antisymm hk (hp.1 k)
  obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
    by_contra! h
    have : p = 0 := funext fun i => le_antisymm (h i) (hp.1 i)
    have hs := hp.2
    simp [this] at hs
  have hjk : j ≠ k := by rintro rfl; linarith
  let q (t : ℝ) (i : Option (Fin n)) := if i = k then t else if i = j then p j - t else p i
  have q0 : q 0 = p := by ext i; by_cases h : i = k <;> by_cases g : i = j <;> simp_all [q]
  have sumq (t : ℝ) : ∑ i, q t i = 1 := by
    calc ∑ i, q t i = ∑ i, (p i + (if i = k then t else 0) - (if i = j then t else 0)) := by
              apply Finset.sum_congr rfl
              intro i _
              by_cases hk' : i = k <;> by_cases hj' : i = j <;> simp_all [q]
         _ = 1 := by simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2]
  let R (t : ℝ) := ent (p j - t) +
    (∑ i ∈ (Finset.univ.erase k).erase j, ent (p i)) + smoothPart G b (dropVacancy (q t))
  have eqF (t : ℝ) : F G b (dropVacancy (q t)) = ent t + R t := by
    unfold F
    rw [withVacancy_dropVacancy (sumq t), ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)]
    have hs : (∑ i ∈ (Finset.univ.erase k).erase j, ent (q t i)) =
        ∑ i ∈ (Finset.univ.erase k).erase j, ent (p i) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      simp [q, hne, (Finset.mem_erase.mp hi).1]
    rw [hs]
    simp [q, hjk, R]
    ring
  have hd : DifferentiableAt ℝ R 0 := by
    have hcoord (i : Fin n) : DifferentiableAt ℝ (fun t => dropVacancy (q t) i) 0 := by
      dsimp [dropVacancy, q]
      split_ifs <;> fun_prop
    have hd' : DifferentiableAt ℝ (fun t => ent (p j - t)) 0 := by
      apply ((Real.hasDerivAt_mul_log (x := p j - 0) (by simpa using hj.ne')).differentiableAt).comp
      fun_prop
    unfold R smoothPart Matrix.mulVec dotProduct
    fun_prop (disch := assumption)
  have hneg := (slope_ent_zero hd).eventually (eventually_lt_atBot 0)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < p j :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hj)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hlt, hneg⟩ := (hpos.and (hsmall.and hneg)).exists
  have hc : ClosedSimplex _ (q t) := by
    refine ⟨fun i => ?_, sumq t⟩
    dsimp [q]
    split_ifs <;> first | exact le_of_lt ht | linarith | exact hp.1 _
  have hm' := hm (dropVacancy (q t)) ((withVacancy_closed_iff _).1
    ((withVacancy_dropVacancy hc.2).symm ▸ hc))
  have h0 : dropVacancy (q 0) = x := by rw [q0]; rfl
  rw [← h0, eqF 0, eqF t] at hm'
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hm') (le_of_lt ht)))
    (by simpa [slope_def_field] using hneg)

def lineSlope (G : M n) (b x v : V n) (t : ℝ) :=
  (∑ k, (Real.log (withVacancy x k + t * liftDir v k) + 1) * liftDir v k) +
    (v ⬝ᵥ (G *ᵥ x) - b ⬝ᵥ v) + t * (v ⬝ᵥ (G *ᵥ v))

theorem line_derivative (G : M n) (hG : G.transpose = G) (b x v : V n) {t : ℝ}
    (ht : ReducedOpenSimplex (line x v t)) :
    HasDerivAt (fun u => F G b (line x v u)) (lineSlope G b x v t) t := by
  have h1 (k : Option (Fin n)) : HasDerivAt (fun u => ent (withVacancy x k + u * liftDir v k))
      ((Real.log (withVacancy x k + t * liftDir v k) + 1) * liftDir v k) t := by
    have hpos := ((withVacancy_open_iff _).2 ht).1 k
    rw [lift_line] at hpos
    have hlin : HasDerivAt (fun u : ℝ => withVacancy x k + u * liftDir v k) (liftDir v k) t := by
      simpa using (((hasDerivAt_id t).mul_const (liftDir v k)).const_add (withVacancy x k))
    exact (Real.hasDerivAt_mul_log hpos.ne').comp t hlin
  have h2 : HasDerivAt (fun u => smoothPart G b x + u * (v ⬝ᵥ (G *ᵥ x) - b ⬝ᵥ v) +
      u ^ 2 * (v ⬝ᵥ (G *ᵥ v)) / 2) ((v ⬝ᵥ (G *ᵥ x) - b ⬝ᵥ v) + t * (v ⬝ᵥ (G *ᵥ v))) t := by
    convert ((((hasDerivAt_id t).mul_const (v ⬝ᵥ (G *ᵥ x) - b ⬝ᵥ v)).const_add (smoothPart G b x)).add
      ((((hasDerivAt_id t).pow 2).mul_const (v ⬝ᵥ (G *ᵥ v))).div_const 2)) using 1 <;> first | rfl | (simp; ring)
  simp only [F, lift_line, smoothLine G hG]
  convert (HasDerivAt.fun_sum (fun k _ => h1 k)).add h2 using 1
  simp [lineSlope, add_assoc]

theorem slope_at_zero (G : M n) (b x v : V n) (hx : ReducedOpenSimplex x) :
    lineSlope G b x v 0 = (frumkinPhi G x - b) ⬝ᵥ v := by
  simp only [lineSlope, zero_mul, add_zero, Fintype.sum_option]
  simp [withVacancy, liftDir, dotProduct, frumkinPhi, Real.log_div (hx.1 _).ne' hx.2.ne',
    Finset.sum_mul, mul_comm]
  ring_nf
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_comm (b _) _, mul_comm (Real.log _) _]
  ring

theorem stationary_min (G : M n) (hG : G.transpose = G) (b x : V n)
    (hx : ReducedOpenSimplex x) (hm : ∀ y, ReducedClosedSimplex y → F G b x ≤ F G b y) :
    frumkinPhi G x = b := by
  funext i
  let v : V n := Pi.single i 1
  have hmin : IsLocalMin (fun t => F G b (line x v t)) 0 := by
    filter_upwards [interiorLine hx v] with t ht
    simpa [line] using hm _ ⟨fun j => (ht.1 j).le, ht.2.le⟩
  have hd := line_derivative G hG b x v (t := 0) (by simpa [line] using hx)
  have h := hmin.hasDerivAt_eq_zero hd
  simpa [slope_at_zero G b x v hx, v, dotProduct_single, sub_eq_zero] using h

theorem exists_interior_min (G : M n) (hG : G.transpose = G) (b : V n) :
    ∃ x, ReducedOpenSimplex x ∧ frumkinPhi G x = b ∧
      ∀ y, ReducedClosedSimplex y → F G b x ≤ F G b y := by
  obtain ⟨x, hx, hm⟩ := exists_closed_min G b
  have hi := minimum_interior G b x hx hm
  exact ⟨x, hi, stationary_min G hG b x hi hm, hm⟩

end

/-! ## Regularised extended directions and loss of local minimality -/

section

variable {n : ℕ}

def curvature (G : M n) (x v : V n) :=
  (∑ k, (liftDir v k)^2 / withVacancy x k) + v ⬝ᵥ (G *ᵥ v)

theorem sum_abs_lift (v : V n) : ∑ k, |liftDir v k| = frumkinL1 v := by
  simp [Fintype.sum_option, liftDir, frumkinL1, add_comm]

theorem negative_interior {G : M n} {v : V n}
    (hv : v ⬝ᵥ (G *ᵥ v) + (frumkinL1 v)^2 < 0) :
    ∃ x, ReducedOpenSimplex x ∧ curvature G x v < 0 := by
  classical
  let w := liftDir v
  let L := ∑ k, |w k|
  let N := (Fintype.card (Option (Fin n)) : ℝ)
  have hnear : ∀ᶠ e : ℝ in 𝓝 0, v ⬝ᵥ (G *ᵥ v) + (L + N * e) * L < 0 := by
    apply ContinuousAt.eventually_lt (f := fun e : ℝ => v ⬝ᵥ (G *ᵥ v) + (L + N * e) * L)
      (g := fun _ => 0) (by fun_prop) continuousAt_const
    simpa only [mul_zero, add_zero, L, w, sum_abs_lift, pow_two] using hv
  obtain ⟨e, he, hsmall⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  let Z := L + N * e
  have hN : 0 < N := by simp [N]; positivity
  have hZ : 0 < Z := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_pos hN he)
  let p := fun k => (|w k| + e) / Z
  have hp : OpenSimplex _ p := by
    refine ⟨fun k => div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) he) hZ, ?_⟩
    change (∑ k, (|w k| + e) / Z) = 1
    rw [← Finset.sum_div, div_eq_one_iff_eq hZ.ne', Finset.sum_add_distrib]
    simp [Z, L, N]
  have hx := (withVacancy_open_iff (dropVacancy p)).1 ((withVacancy_dropVacancy hp.2).symm ▸ hp)
  refine ⟨dropVacancy p, hx, ?_⟩
  have hterm (k) : (w k)^2 / p k ≤ |w k| * Z := by
    have h := add_pos_of_nonneg_of_pos (abs_nonneg (w k)) he
    rw [div_le_iff₀ (hp.1 k)]
    dsimp [p]
    field_simp
    nlinarith [sq_abs (w k), mul_nonneg (abs_nonneg (w k)) he.le]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hterm k
  rw [← Finset.sum_mul] at hsum
  unfold curvature
  rw [withVacancy_dropVacancy hp.2]
  change (∑ k, w k ^ 2 / p k) + _ < 0
  change v ⬝ᵥ (G *ᵥ v) + Z * L < 0 at hsmall
  change (∑ k, w k ^ 2 / p k) ≤ L * Z at hsum
  linarith [mul_comm L Z]

theorem line_second (G : M n) (hG : G.transpose = G) (b x v : V n) (hx : ReducedOpenSimplex x) :
    deriv (deriv (fun u => F G b (line x v u))) 0 = curvature G x v := by
  have he : deriv (fun u => F G b (line x v u)) =ᶠ[𝓝 0] lineSlope G b x v := by
    filter_upwards [interiorLine hx v] with t ht using (line_derivative G hG b x v ht).deriv
  rw [he.deriv_eq]
  have ht (k) : HasDerivAt (fun t : ℝ => (Real.log (withVacancy x k + t * liftDir v k) + 1) *
      liftDir v k) ((liftDir v k)^2 / withVacancy x k) 0 := by
    have hl : HasDerivAt (fun t : ℝ => withVacancy x k + t * liftDir v k) (liftDir v k) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (liftDir v k)).const_add (withVacancy x k))
    have hn : withVacancy x k + 0 * liftDir v k ≠ 0 := by simpa using (((withVacancy_open_iff _).2 hx).1 k).ne'
    convert (((hl.log hn).add_const 1).mul_const (liftDir v k)) using 1
    simp
    ring
  apply HasDerivAt.deriv
  unfold lineSlope curvature
  convert ((HasDerivAt.fun_sum (fun k _ => ht k)).add_const
    (v ⬝ᵥ (G *ᵥ x) - b ⬝ᵥ v)).add ((hasDerivAt_id (0 : ℝ)).mul_const (v ⬝ᵥ (G *ᵥ v))) using 1 <;> first | rfl | simp

theorem not_minimum_of_negative (G : M n) (hG : G.transpose = G) {x v : V n}
    (hx : ReducedOpenSimplex x) (hc : curvature G x v < 0) :
    ¬IsLocalMin (F G (frumkinPhi G x)) x := by
  intro hm
  let f := fun t => F G (frumkinPhi G x) (line x v t)
  have h0 : line x v 0 = x := by simp [line]
  have hl : Tendsto (line x v) (𝓝 0) (𝓝 x) := by
    simpa only [h0] using (show ContinuousAt (line x v) 0 from (show Continuous (line x v) by unfold line; fun_prop).continuousAt).tendsto
  have hmin : IsLocalMin f 0 := by
    change ∀ᶠ t in 𝓝 0, f 0 ≤ f t
    simpa [f, h0] using hl.eventually hm
  have hd := line_derivative G hG (frumkinPhi G x) x v (t := 0) (by simpa only [h0] using hx)
  have hsecond : deriv (deriv f) 0 < 0 := by rwa [line_second G hG _ _ _ hx]
  have hmax := isLocalMax_of_deriv_deriv_neg hsecond hmin.deriv_eq_zero hd.continuousAt
  have he : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [hmin, hmax] with t ht ht' using le_antisymm ht' ht
  have hh := he.deriv.deriv_eq
  simp at hh
  linarith

theorem two_solutions_of_negative (G : M n) (hG : G.transpose = G)
    (h : ∃ v, v ⬝ᵥ (G *ᵥ v) + (frumkinL1 v)^2 < 0) :
    ∃ b x y, ReducedOpenSimplex x ∧ ReducedOpenSimplex y ∧
      frumkinPhi G x = b ∧ frumkinPhi G y = b ∧ x ≠ y := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨x, hx, hc⟩ := negative_interior hv
  obtain ⟨y, hy, he, hm⟩ := exists_interior_min G hG (frumkinPhi G x)
  refine ⟨_, x, y, hx, hy, rfl, he, ?_⟩
  rintro rfl
  apply not_minimum_of_negative G hG hx hc
  filter_upwards [openReduced.mem_nhds hx] with z hz
  exact hm z ⟨fun i => (hz.1 i).le, hz.2.le⟩

end

/-! ## Strict secant inequality, including the threshold case -/

section

variable {n : ℕ}

theorem secant_strict {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    (v-u)^2 / ((u+v)/2) < (Real.log v - Real.log u)*(v-u) := by
  let g := fun t => Real.log t - Real.log u - 2*(t-u)/(u+t)
  have hd {t : ℝ} (ht : 0 < t) :
      HasDerivAt g ((t-u)^2/(t*(u+t)^2)) t := by
    have idt := hasDerivAt_id t
    have h := ((Real.hasDerivAt_log ht.ne').sub_const (Real.log u)).sub
      (((idt.sub_const u).const_mul 2).div (idt.const_add u) (add_pos hu ht).ne')
    convert h using 1 <;> first | rfl | (dsimp; field_simp; ring)
  have hinc : StrictMonoOn g (Ici u) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun t ht =>
      (hd (hu.trans_le ht)).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd (hu.trans ht)).deriv]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr ht)) (mul_pos (hu.trans ht) (sq_pos_of_pos (add_pos hu (hu.trans ht))))
  have h := hinc (Set.mem_Ici.mpr (le_refl u)) huv.le huv
  simp [g] at h
  have hs := (div_lt_iff₀ (add_pos hu (hu.trans huv))).mp (show 2*(v-u)/(u+v) < Real.log v-Real.log u by linarith)
  rw [div_lt_iff₀ (half_pos (add_pos hu (hu.trans huv)))]
  nlinarith [mul_pos (sub_pos.mpr huv) (sub_pos.mpr hs)]

theorem secant_bound {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v-u)^2 / ((u+v)/2) ≤ (Real.log v-Real.log u)*(v-u) ∧
    (u ≠ v → (v-u)^2 / ((u+v)/2) < (Real.log v-Real.log u)*(v-u)) := by
  rcases lt_trichotomy u v with h|rfl|h
  · exact ⟨(secant_strict hu h).le,fun _ => secant_strict hu h⟩
  · simp
  · have he := secant_strict hv h
    rw [add_comm v u] at he
    have ha : (u-v)^2=(v-u)^2 := by ring
    have hb : (Real.log u-Real.log v)*(u-v)=(Real.log v-Real.log u)*(v-u) := by ring
    rw [ha,hb] at he
    exact ⟨he.le,fun _ => he⟩

theorem phi_injective {G : M n} (hg : FrumkinMonostableMatrix G) {x y : V n}
    (hx : ReducedOpenSimplex x) (hy : ReducedOpenSimplex y) (he : frumkinPhi G x=frumkinPhi G y) : x=y := by
  classical
  by_contra hne
  let p := withVacancy x
  let q := withVacancy y
  let v := y-x
  let w := liftDir v
  let m := fun i => (p i+q i)/2
  have hp := (withVacancy_open_iff _).2 hx
  have hq := (withVacancy_open_iff _).2 hy
  have hm i : 0 < m i := half_pos (add_pos (hp.1 i) (hq.1 i))
  have hsum : ∑ i, m i = 1 := by
    simp only [m,← Finset.sum_div,Finset.sum_add_distrib]
    change ((∑ i, withVacancy x i)+(∑ i, withVacancy y i))/2 = 1
    rw [sum_withVacancy,sum_withVacancy]; norm_num
  have hw i : w i = q i-p i := by
    have ht := lift_line x v 1 i
    have hline : line x v 1 = y := by simp [line,v]
    rw [hline,one_mul] at ht
    change liftDir v i = withVacancy y i-withVacancy x i
    linarith
  have hb := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i => |w i|) (fun i _ => hm i)
  simp only [hsum, div_one, sq_abs] at hb
  have hs : (∑ i, (w i)^2/m i) < ∑ i,(Real.log (q i)-Real.log (p i))*w i := by
    apply Finset.sum_lt_sum
    · intro i _
      rw [hw]
      exact (secant_bound (hp.1 i) (hq.1 i)).1
    · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using hne
      refine ⟨some i,Finset.mem_univ _,?_⟩
      rw [hw]
      exact (secant_bound (hp.1 _) (hq.1 _)).2 hi
  have hh := hg v
  rw [← sum_abs_lift] at hh
  change 0 ≤ v ⬝ᵥ (G *ᵥ v) + (∑ i, |w i|)^2 at hh
  have hslope : lineSlope G 0 y v 0 = lineSlope G 0 x v 0 := by rw [slope_at_zero _ _ _ _ hy,slope_at_zero _ _ _ _ hx,he]
  have hv : v ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ y) - v ⬝ᵥ (G *ᵥ x) := by simp [v,mulVec_sub,dotProduct_sub]
  simp only [lineSlope,zero_mul,add_zero,zero_dotProduct,sub_zero] at hslope
  have hslog : (∑ i,(Real.log (q i)-Real.log (p i))*w i) =
      (∑ i,(Real.log (q i)+1)*w i) - (∑ i,(Real.log (p i)+1)*w i) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; ring
  rw [hslog] at hs
  change (∑ i, (Real.log (q i)+1)*w i)+_ = (∑ i, (Real.log (p i)+1)*w i)+_ at hslope
  linarith

theorem frumkin_monostable_iff (G : M n) (hG : G.transpose = G) :
    FrumkinMonostableMatrix G ↔ ∀ b, ∃! x, ReducedOpenSimplex x ∧ frumkinPhi G x=b := by
  constructor
  · intro h b
    obtain ⟨x,hx,he,_⟩ := exists_interior_min G hG b
    exact ⟨x,⟨hx,he⟩,fun y hy => phi_injective h hy.1 hx (hy.2.trans he.symm)⟩
  · intro h v
    by_contra! hv
    obtain ⟨b,x,y,hx,hy,ex,ey,hn⟩ := two_solutions_of_negative G hG ⟨v,hv⟩
    exact hn ((h b).unique ⟨hx,ex⟩ ⟨hy,ey⟩)

end

/-! ## Channel sums and entropy production -/

section

variable {n m : ℕ} (N : FrumkinAdsorptionNetwork n m) (e : ℝ)

def preF (i : Fin n) := ∑ r, N.kp i r * Real.exp (N.β i r * N.z i r * e)
def preR (i : Fin n) := ∑ r, N.km i r * Real.exp (-(1-N.β i r) * N.z i r * e)
def rateF (x : V n) (i : Fin n) :=
  preF N e i * Real.exp (-N.α i * (N.c i + (N.G *ᵥ x) i))
def rateR (x : V n) (i : Fin n) :=
  preR N e i * Real.exp ((1-N.α i) * (N.c i + (N.G *ᵥ x) i))
def networkBias (i : Fin n) := Real.log (preF N e i) - Real.log (preR N e i) - N.c i

theorem vf_rates (x : V n) (i : Fin n) : frumkinVF N e x i =
    vacancy x * rateF N e x i - x i * rateR N e x i := by
  simp only [frumkinVF, frumkinForward, frumkinReverse, rateF, rateR, preF, preR,
    Real.exp_sub, Real.exp_add, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (· - ·) <;> apply Finset.sum_congr rfl <;> intro r _
  · rw [neg_mul, Real.exp_neg]
    ring
  · ring

theorem rates_pos (hm : 1 ≤ m) (i : Fin n) :
    0 < preF N e i ∧ 0 < preR N e i := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ⟨Finset.sum_pos (fun r _ => mul_pos (N.kp_pos i r) (Real.exp_pos _)) Finset.univ_nonempty,
    Finset.sum_pos (fun r _ => mul_pos (N.km_pos i r) (Real.exp_pos _)) Finset.univ_nonempty⟩

theorem rate_pos (hm : 1 ≤ m) (x : V n) (i : Fin n) :
    0 < rateF N e x i ∧ 0 < rateR N e x i :=
  ⟨mul_pos (rates_pos N e hm i).1 (Real.exp_pos _), mul_pos (rates_pos N e hm i).2 (Real.exp_pos _)⟩

theorem log_rate_ratio (hm : 1 ≤ m) {x : V n} (hx : ReducedOpenSimplex x) (i : Fin n) :
    Real.log ((vacancy x * rateF N e x i)/(x i * rateR N e x i)) =
      networkBias N e i - frumkinPhi N.G x i := by
  obtain ⟨hf, hr⟩ := rates_pos N e hm i
  simp [Real.log_div, Real.log_mul, hx.1 i |>.ne', hx.2.ne',
    rateF, rateR, hf.ne', hr.ne', networkBias, frumkinPhi, Real.exp_ne_zero]
  ring

def production (x : V n) := ∑ i, frumkinVF N e x i *
  Real.log ((vacancy x * rateF N e x i)/(x i * rateR N e x i))

theorem flux_entropy {f r : ℝ} (hf : 0 < f) (hr : 0 < r) :
    0 ≤ (f-r)*Real.log (f/r) ∧ ((f-r)*Real.log (f/r) = 0 ↔ f=r) := by
  rcases lt_trichotomy f r with h|rfl|h
  · have hl := Real.log_neg (div_pos hf hr) ((div_lt_one hr).2 h)
    have hp := mul_pos_of_neg_of_neg (sub_neg.mpr h) hl
    simp [hp.le, hp.ne', h.ne]
  · simp
  · have hl := Real.log_pos ((one_lt_div hr).2 h)
    have hp := mul_pos (sub_pos.mpr h) hl
    simp [hp.le, hp.ne', h.ne']

theorem production_sign (hm : 1 ≤ m) {x : V n} (hx : ReducedOpenSimplex x) :
    0 ≤ production N e x ∧ (production N e x = 0 ↔ frumkinVF N e x = 0) := by
  have h i := flux_entropy (mul_pos hx.2 (rate_pos N e hm x i).1)
    (mul_pos (hx.1 i) (rate_pos N e hm x i).2)
  unfold production
  simp only [vf_rates]
  refine ⟨Finset.sum_nonneg fun i _ => (h i).1, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (h i).1)]
  simp only [Finset.mem_univ, forall_const, (h _).2]
  constructor
  · intro hz
    funext i
    simp [vf_rates, hz i]
  · intro hz i
    exact sub_eq_zero.mp (by simpa [vf_rates] using congrFun hz i)

theorem F_diff (G : M n) (b : V n) {x : V n} (hx : ReducedOpenSimplex x) :
    DifferentiableAt ℝ (F G b) x := by
  unfold F
  apply DifferentiableAt.fun_add
  · apply DifferentiableAt.fun_sum
    intro k _
    have hp := ((withVacancy_open_iff _).2 hx).1 k
    have hd : DifferentiableAt ℝ (fun y : V n => withVacancy y k) x := by
      cases k <;> simp [withVacancy, vacancy] <;> fun_prop
    exact hd.mul (hd.log hp.ne')
  · unfold smoothPart Matrix.mulVec dotProduct
    fun_prop

theorem energy_descent (hm : 1 ≤ m) {z : ℝ → V n} {t : ℝ}
    (hx : ReducedOpenSimplex (z t)) (hd : HasDerivAt z (frumkinVF N e (z t)) t) :
    HasDerivAt (fun u => F N.G (networkBias N e) (z u)) (-production N e (z t)) t := by
  let x := z t
  let v := frumkinVF N e x
  let b := networkBias N e
  have h := (F_diff N.G b hx).hasFDerivAt
  have hl : HasDerivAt (line x v) v 0 := by
    change HasDerivAt (fun t : ℝ => x + t • v) v 0
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have h' := h.comp_hasDerivAt t hd
  have h0 : line x v 0 = x := by simp [line]
  have hh : HasFDerivAt (F N.G b) (fderiv ℝ (F N.G b) x) (line x v 0) := by rw [h0]; exact h
  have hline := hh.comp_hasDerivAt 0 hl
  have hs := hline.unique (line_derivative N.G N.symmetric b x v (t := 0) (by rwa [h0]))
  rw [slope_at_zero _ _ _ _ hx] at hs
  convert h' using 1
  · rfl
  change -production N e x = (fderiv ℝ (F N.G b) x) v
  rw [hs]
  simp [production, dotProduct, log_rate_ratio N e hm hx, b, v, x, mul_sub, mul_comm]

end

/-! ## Forward invariance from the boundary -/

section

variable {n m : ℕ}

theorem stays_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ f a)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioc a b, f t < 0 → ∃ d > 0, HasDerivAt f d t) : 0 ≤ f b := by
  by_contra! hb
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc
  have htb := hm (right_mem_Icc.mpr hab)
  have htneg := htb.trans_lt hb
  have hat : a < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  obtain ⟨d, hpos, hd⟩ := hd t ⟨hat,ht.2⟩ htneg
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.eventually (lt_mem_nhds hpos)
  have hlt : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
  obtain ⟨u, hut, hau, hsu⟩ := (hlt.and ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hat)).and hs)).exists
  have hu := hm (show u ∈ Icc a b from ⟨hau.le,hut.le.trans ht.2⟩)
  rw [slope_def_field] at hsu
  exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (sub_nonpos.mpr hut.le))) hsu

theorem invariant_near (N : FrumkinAdsorptionNetwork n m) (hm : 1 ≤ m) (e : ℝ)
    {W : V n → V n} {U : Set (V n)} (hU : IsOpen U)
    (hin : ∀ p, ReducedClosedSimplex p → p ∈ U) (hag : EqOn W (frumkinVF N e) U)
    {z : V n} (hz : ReducedClosedSimplex z) {x : ℝ → V n}
    (sol : IsGlobalForwardSolution W z x) :
    ∀ T ≥ 0, ReducedClosedSimplex (x T) := by
  have cont : ContinuousOn x (Ici 0) := fun t ht => (sol.1.2 t ht).continuousWithinAt
  have cvs : Continuous (vacancy (ι := Fin n)) := by unfold vacancy; fun_prop
  have hdS (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun u => vacancy (x u))
      (-∑ i, W (x t) i) (Ici 0) t :=
    (HasDerivWithinAt.fun_sum (fun i _ => (hasDerivWithinAt_pi.mp (sol.1.2 t ht)) i)).const_sub 1
  intro T hT
  let S := {t | ReducedClosedSimplex (x t)}
  suffices Icc 0 T ⊆ S from this ⟨hT,le_rfl⟩
  apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
  · rw [inter_comm]
    exact (cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc redCompact.isClosed
  · simpa [S, sol.1.1] using hz
  intro t ht
  obtain ⟨hc,hat,_⟩ := ht
  have hx : ReducedClosedSimplex (x t) := hc
  have hs : ∀ᶠ u in 𝓝[>] t, 0 < vacancy (x u) := by
    rcases hx.2.eq_or_lt with hzero|hpos
    · have hy : ∃ j, 0 < x t j := by
        by_contra! hall
        have h : x t = 0 := funext fun i => le_antisymm (hall i) (hx.1 i)
        simp [h, vacancy] at hzero
      obtain ⟨j,hj⟩ := hy
      have hsum : 0 < ∑ i, x t i * rateR N e (x t) i :=
        Finset.sum_pos' (fun i _ => mul_nonneg (hx.1 i) (rate_pos N e hm _ i).2.le)
          ⟨j, Finset.mem_univ _, mul_pos hj (rate_pos N e hm _ j).2⟩
      have hD : 0 < -∑ i, W (x t) i := by
        rw [hag (hin _ hx)]
        simpa [vf_rates, ← hzero] using hsum
      have hd := (hdS t hat).mono (show Ioi t ⊆ Ici 0 from fun u hu => hat.trans (le_of_lt hu))
      have hsl := ((hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp hd).eventually (lt_mem_nhds hD)
      filter_upwards [self_mem_nhdsWithin, hsl] with u hu hh
      rw [slope_def_field] at hh
      have hh' := (div_pos_iff_of_pos_right (sub_pos.mpr (show t < u from hu))).mp hh
      simpa [← hzero] using hh'
    · have htend := ((cvs.continuousAt.comp_continuousWithinAt (cont t hat)).tendsto).mono_left
        (nhdsWithin_mono t (show Ioi t ⊆ Ici 0 from fun u hu => hat.trans (le_of_lt hu)))
      exact htend.eventually (lt_mem_nhds hpos)
  have hloc : ∀ᶠ u in 𝓝[>] t, x u ∈ U :=
    ((cont t hat).tendsto.mono_left (nhdsWithin_mono t
      (show Ioi t ⊆ Ici 0 from fun u hu => hat.trans (le_of_lt hu)))) (hU.mem_nhds (hin _ hx))
  obtain ⟨b,htb,hgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hs.and hloc)
  apply mem_nhdsGT_iff_exists_Ioc_subset.mpr
  refine ⟨b,htb,?_⟩
  intro u hu
  refine ⟨fun i => ?_, (hgood hu).1.le⟩
  apply stays_nonneg hu.1.le (hx.1 i)
  · exact (continuous_apply i).comp_continuousOn (cont.mono (fun _ h => hat.trans h.1))
  intro w hw hwneg
  have hwpos := hat.trans_lt hw.1
  have hder := hasDerivAt_pi.mp (sol.2 w hwpos) i
  refine ⟨_,?_,hder⟩
  have hwU := hgood (show w ∈ Ioc t b from ⟨hw.1,hw.2.trans hu.2⟩)
  rw [hag hwU.2,vf_rates]
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hwneg.le (rate_pos N e hm _ i).2.le) (mul_pos hwU.1 (rate_pos N e hm _ i).1))

theorem invariant (N : FrumkinAdsorptionNetwork n m) (hm : 1 ≤ m) (e : ℝ)
    {z : V n} (hz : ReducedClosedSimplex z) {x : ℝ → V n}
    (sol : IsGlobalForwardSolution (frumkinVF N e) z x) :
    ∀ T ≥ 0, ReducedClosedSimplex (x T) := by
  exact invariant_near N hm e isOpen_univ (fun _ _ => mem_univ _) (fun _ _ => rfl) hz sol

end

/-! ## Uniform lower bounds for vacancy and coverage -/

section

variable {n m : ℕ}

theorem lower_after {y d : ℝ → ℝ} {a c g : ℝ} (hc : 0 < c) (hg : 0 < g)
    (h0 : 0 ≤ y a) (hy : ContinuousOn y (Ici a))
    (hd : ∀ t > a, HasDerivAt y (d t) t)
    (hpush : ∀ t > a, y t < c → g ≤ d t) :
    ∀ t ≥ a+c/g, c ≤ y t := by
  intro t ht
  have hga := div_pos hc hg
  have hat : a < t := by linarith
  by_cases h : ∃ s ∈ Icc a t, c ≤ y s
  · obtain ⟨s,hs,hsc⟩ := h
    have h' := stays_nonneg (f := fun v => y v - c) hs.2 (sub_nonneg.mpr hsc)
      ((hy.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs.1))).sub continuousOn_const) (by
        intro v hv hvneg
        have hav := hs.1.trans_lt hv.1
        exact ⟨_,hg.trans_le (hpush v hav (sub_neg.mp hvneg)),(hd v hav).sub_const c⟩)
    exact sub_nonneg.mp h'
  push Not at h
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope y d hat (hy.mono Icc_subset_Ici_self)
    (fun u hu => hd u hu.1)
  have h1 := hpush s hs.1 (h s ⟨hs.1.le,hs.2.le⟩)
  rw [he, le_div_iff₀ (sub_pos.mpr hat)] at h1
  have h2 : c ≤ (t-a)*g := (div_le_iff₀ hg).mp (by linarith)
  linarith [mul_comm g (t-a)]

theorem rate_bounds (N : FrumkinAdsorptionNetwork n m) (hm : 1 ≤ m) (e : ℝ)
    [Nonempty (Fin n)] :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ x, ReducedClosedSimplex x → ∀ i,
      k ≤ rateF N e x i ∧ k ≤ rateR N e x i ∧ rateF N e x i ≤ K ∧ rateR N e x i ≤ K := by
  let S := {x : V n | ReducedClosedSimplex x} ×ˢ (univ : Set (Fin n))
  have hS : IsCompact S := redCompact.prod isCompact_univ
  have hne : S.Nonempty := ⟨(0,Classical.choice inferInstance),by simp [S,ReducedClosedSimplex,vacancy]⟩
  have cf : Continuous (fun z : V n × Fin n => rateF N e z.1 z.2) := by
    apply continuous_prod_of_discrete_right.mpr
    intro i
    unfold rateF Matrix.mulVec dotProduct
    fun_prop
  have cr : Continuous (fun z : V n × Fin n => rateR N e z.1 z.2) := by
    apply continuous_prod_of_discrete_right.mpr
    intro i
    unfold rateR Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨l,hl,hmin⟩ := hS.exists_isMinOn hne (cf.min cr).continuousOn
  obtain ⟨u,hu,hmax⟩ := hS.exists_isMaxOn hne (cf.max cr).continuousOn
  refine ⟨min (rateF N e l.1 l.2) (rateR N e l.1 l.2),max (rateF N e u.1 u.2) (rateR N e u.1 u.2),lt_min (rate_pos N e hm l.1 l.2).1 (rate_pos N e hm _ _).2,
    lt_of_lt_of_le (rate_pos N e hm u.1 u.2).1 (le_max_left _ _),?_⟩
  intro x hx i
  have hz : (x,i) ∈ S := ⟨hx,mem_univ _⟩
  have hlo := isMinOn_iff.mp hmin (x, i) hz
  have hhi := isMaxOn_iff.mp hmax (x, i) hz
  exact ⟨hlo.trans (min_le_left ..), hlo.trans (min_le_right ..),
    (le_max_left ..).trans hhi, (le_max_right ..).trans hhi⟩

theorem persistence (N : FrumkinAdsorptionNetwork n m) (hm : 1 ≤ m) (e : ℝ) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧ ∀ z, ReducedClosedSimplex z → ∀ x,
      IsGlobalForwardSolution (frumkinVF N e) z x → ∀ t ≥ T,
      δ ≤ vacancy (x t) ∧ ∀ i, δ ≤ x t i := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    exact ⟨1,1,zero_lt_one,zero_lt_one,fun _ _ _ _ _ _ =>
      ⟨by simp [vacancy], fun i => isEmptyElim i⟩⟩
  | inr h =>
    obtain ⟨k,K,hk,hK,hb⟩ := rate_bounds N hm e
    let B := k+n*K
    have hB : 0 < B := by dsimp [B]; positivity
    let s := k/(2*B)
    have hs : 0 < s := by dsimp [s]; positivity
    let q := s*k/(2*K)
    have hq : 0 < q := by dsimp [q]; positivity
    let T := s/(k/2)
    have hT : 0 < T := by dsimp [T]; positivity
    refine ⟨min s q, T+q/(s*k/2),lt_min hs hq,by positivity,?_⟩
    intro z hz x sol t ht
    have inv := invariant N hm e hz sol
    have cont : ContinuousOn x (Ici 0) := fun u hu => (sol.1.2 u hu).continuousWithinAt
    let d := fun u => -∑ i, frumkinVF N e (x u) i
    have hds (u : ℝ) (hu : 0 < u) : HasDerivAt (fun v => vacancy (x v)) (d u) u :=
      (HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pi.mp (sol.2 u hu)) i)).const_sub 1
    have hslow : ∀ u ≥ T, s ≤ vacancy (x u) := by
      intro u hu
      apply lower_after (d := d) (a := 0) hs (half_pos hk) (inv 0 le_rfl).2
        ((show Continuous (vacancy (ι := Fin n)) by unfold vacancy; fun_prop).comp_continuousOn cont) hds _ u (by simpa [T] using hu)
      intro u hu hsu
      change vacancy (x u) < s at hsu
      have h := inv u hu.le
      have hi (i : Fin n) : vacancy (x u)*rateF N e (x u) i - x u i*rateR N e (x u) i ≤
          vacancy (x u)*K - x u i*k := by
        have hh := hb _ h i
        exact sub_le_sub (mul_le_mul_of_nonneg_left hh.2.2.1 h.2) (mul_le_mul_of_nonneg_left hh.2.1 (h.1 i))
      have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
      simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,← Finset.sum_mul] at hh
      have hmass : ∑ i, x u i = 1 - vacancy (x u) := by simp [vacancy]
      rw [hmass] at hh
      have hsmall := (lt_div_iff₀ (show 0 < 2*B by positivity)).mp hsu
      dsimp [B] at hsmall
      simp only [d,vf_rates,Finset.sum_sub_distrib]
      nlinarith
    have ht' : T ≤ t := by have := div_pos hq (half_pos (mul_pos hs hk)); linarith
    refine ⟨(min_le_left ..).trans (hslow t ht'),fun i => (min_le_right ..).trans ?_⟩
    apply lower_after (a := T) (d := fun u => frumkinVF N e (x u) i) hq
      (half_pos (mul_pos hs hk)) ((inv T hT.le).1 i)
      ((continuous_apply i).comp_continuousOn (cont.mono (Ici_subset_Ici.mpr hT.le)))
      (fun u hu => hasDerivAt_pi.mp (sol.2 u (hT.trans hu)) i) _ t ht
    intro u hu hqu
    have hx := inv u (hT.trans hu).le
    obtain ⟨hf,_,_,hr⟩ := hb _ hx i
    have h1 := mul_le_mul (hslow _ hu.le) hf hk.le hx.2
    have h2 := mul_le_mul_of_nonneg_left hr (hx.1 i)
    have h3 := (lt_div_iff₀ (show 0 < 2*K by positivity)).mp hqu
    change x u i * (2*K) < s*k at h3
    rw [vf_rates]
    linarith

end

/-! ## Energy separation and convergence of every forward trajectory -/

section

variable {n m : ℕ} (N : FrumkinAdsorptionNetwork n m) (hm : 1 ≤ m) (e : ℝ)

include hm in
theorem stationary_iff {x : V n} (hx : ReducedOpenSimplex x) :
    frumkinVF N e x = 0 ↔ frumkinPhi N.G x = networkBias N e := by
  constructor <;> intro h <;> funext i
  · have h' := congrFun h i
    rw [vf_rates] at h'
    have he := sub_eq_zero.mp (show _ - _ = (0:ℝ) from h')
    have hl := log_rate_ratio N e hm hx i
    rw [he,div_self (mul_pos (hx.1 i) (rate_pos N e hm x i).2).ne', Real.log_one] at hl
    linarith
  · have hl := log_rate_ratio N e hm hx i
    rw [h,sub_self] at hl
    have hp := div_pos (mul_pos hx.2 (rate_pos N e hm x i).1) (mul_pos (hx.1 i) (rate_pos N e hm x i).2)
    have he := (Real.strictMonoOn_log.injOn (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1))
      (hl.trans Real.log_one.symm))
    rw [vf_rates,(div_eq_one_iff_eq (mul_pos (hx.1 i) (rate_pos N e hm x i).2).ne').mp he,sub_self]
    rfl

theorem compact_core (d : ℝ) :
    IsCompact {x : V n | ReducedClosedSimplex x ∧ d ≤ vacancy x ∧ ∀ i, d ≤ x i} := by
  apply redCompact.inter_right (t := {x : V n | d ≤ vacancy x ∧ ∀ i, d ≤ x i})
  change IsClosed ({x : V n | d ≤ vacancy x} ∩ {x | ∀ i, d ≤ x i})
  apply IsClosed.inter (isClosed_le continuous_const (by unfold vacancy; fun_prop))
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

include hm in
theorem continuousProduction {x : V n} (hx : ReducedOpenSimplex x) :
    ContinuousAt (production N e) x := by
  unfold production
  apply tendsto_finsetSum
  intro i _
  have hf : Continuous (fun z => rateF N e z i) := by unfold rateF Matrix.mulVec dotProduct; fun_prop
  have hr : Continuous (fun z => rateR N e z i) := by unfold rateR Matrix.mulVec dotProduct; fun_prop
  have hs : Continuous (vacancy (ι := Fin n)) := by unfold vacancy; fun_prop
  have hratio := div_pos (mul_pos hx.2 (rate_pos N e hm x i).1) (mul_pos (hx.1 i) (rate_pos N e hm x i).2)
  simp_rw [vf_rates]
  apply ContinuousAt.fun_mul
  · fun_prop
  · exact ((hs.continuousAt.mul hf.continuousAt).div ((continuous_apply i).continuousAt.mul hr.continuousAt)
      (mul_pos (hx.1 i) (rate_pos N e hm x i).2).ne').log hratio.ne'

include hm in
theorem all_converge (hg : FrumkinMonostableMatrix N.G) :
    ∃ star, ReducedOpenSimplex star ∧ frumkinVF N e star = 0 ∧
      (∀ y, ReducedOpenSimplex y → frumkinVF N e y = 0 → y = star) ∧
      ∀ z, ReducedClosedSimplex z → ∀ x, IsGlobalForwardSolution (frumkinVF N e) z x →
        Tendsto x atTop (𝓝 star) := by
  let E := F N.G (networkBias N e)
  let D := production N e
  obtain ⟨star,hs,he,hmin⟩ := exists_interior_min N.G N.symmetric (networkBias N e)
  have zero := (stationary_iff N hm e hs).2 he
  have uniq {y} (hy : ReducedOpenSimplex y) (hz : frumkinVF N e y = 0) : y = star :=
    phi_injective hg hy hs (((stationary_iff N hm e hy).1 hz).trans he.symm)
  have emin {y} (hy : ReducedClosedSimplex y) (hne : y ≠ star) : E star < E y := by
    apply lt_of_le_of_ne (hmin y hy)
    intro h
    have hglobal : ∀ u, ReducedClosedSimplex u → E y ≤ E u := fun u hu => h.ge.trans (hmin u hu)
    have hi := minimum_interior N.G _ y hy hglobal
    exact hne (phi_injective hg hi hs ((stationary_min N.G N.symmetric _ y hi hglobal).trans he.symm))
  refine ⟨star,hs,zero,fun _ => uniq,?_⟩
  intro z hz x sol
  obtain ⟨d,T,hd,hT,hpersist⟩ := persistence N hm e
  let K := {w : V n | ReducedClosedSimplex w ∧ d ≤ vacancy w ∧ ∀ i, d ≤ w i}
  have hK : IsCompact K := compact_core d
  have hmem (u : ℝ) (hu : T ≤ u) : x u ∈ K :=
    ⟨invariant N hm e hz sol _ (hT.le.trans hu),hpersist z hz x sol u hu⟩
  have hopen {w : V n} (hw : w ∈ K) : ReducedOpenSimplex w := ⟨fun i => hd.trans_le (hw.2.2 i),hd.trans_le hw.2.1⟩
  have hder (u : ℝ) (hu : T ≤ u) : HasDerivAt (fun t => E (x t)) (-D (x u)) u :=
    energy_descent N e hm (hopen (hmem _ hu)) (sol.2 u (hT.trans_le hu))
  have hmono : AntitoneOn (fun t => E (x t)) (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (fun u hu => (hder _ hu).continuousAt.continuousWithinAt)
      (fun u hu => (hder _ (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    have ht : T ≤ u := interior_subset hu
    rw [(hder _ ht).deriv]
    exact neg_nonpos.mpr (production_sign N e hm (hopen (hmem _ ht))).1
  apply Metric.tendsto_nhds.mpr
  intro r hr
  let B := K ∩ {w | r ≤ dist w star}
  by_cases hB : B.Nonempty
  · obtain ⟨w,hw,hwm⟩ := (hK.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))).exists_isMinOn
      hB (continuousF N.G (networkBias N e)).continuousOn
    have hg' : E star < E w := emin hw.1.1 (by rintro rfl; have h := hw.2; simp at h; linarith)
    have hit : ∃ u ≥ T, E (x u) < E w := by
      by_contra! hstay
      let C := K ∩ {u | E w ≤ E u}
      have hC : IsCompact C := hK.inter_right (isClosed_le continuous_const (continuousF N.G _))
      have inC (u : ℝ) (hu : T ≤ u) : x u ∈ C := ⟨hmem u hu,hstay u hu⟩
      obtain ⟨p,hp,hpmin⟩ := hC.exists_isMinOn ⟨x T,inC T le_rfl⟩ (f := D)
        (fun y hy => (continuousProduction N hm e (hopen hy.1)).continuousWithinAt)
      have hD : 0 < D p := by
        apply lt_of_le_of_ne (production_sign N e hm (hopen hp.1)).1
        intro h
        have hz' := (production_sign N e hm (hopen hp.1)).2.mp h.symm
        have hp' := uniq (hopen hp.1) hz'
        exact (not_le_of_gt hg') (hp' ▸ hp.2)
      let v := T + (E (x T)-E star+1)/(D p)
      have hdiff := hmin _ (hmem T le_rfl).1
      have hnum : 0 < E (x T)-E star+1 := by change E star ≤ E (x T) at hdiff; linarith
      have hv : T < v := lt_add_of_pos_right _ (div_pos hnum hD)
      obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope (fun t => E (x t)) (fun t => -D (x t))
        hv (fun u hu => (hder _ hu.1).continuousAt.continuousWithinAt)
        (fun u hu => hder _ hu.1.le)
      have hp' := hpmin (inC u hu.1.le)
      change D p ≤ D (x u) at hp'
      have hbound : (E (x v)-E (x T))/(v-T) ≤ -D p := by linarith
      have hbound := (div_le_iff₀ (sub_pos.mpr hv)).mp hbound
      have hh : D p * (v-T) = E (x T)-E star+1 := by dsimp [v]; field_simp; ring
      have hlast : E star ≤ E (x v) := hmin _ (hmem v hv.le).1
      linarith
    obtain ⟨u,hu,hit⟩ := hit
    filter_upwards [eventually_ge_atTop u] with v hv
    by_contra! hn
    have h := hwm (show x v ∈ B from ⟨hmem v (hu.trans hv),hn⟩)
    exact (not_le_of_gt ((hmono hu (hu.trans hv) hv).trans_lt hit)) h
  · filter_upwards [eventually_ge_atTop T] with u hu
    exact lt_of_not_ge (fun h => hB ⟨x u,hmem u hu,h⟩)

end

/-! ## Existence, continuation and uniqueness on the forward half-line -/

section

open Metric
open scoped NNReal

variable {n m : ℕ}

theorem vf_smooth (N : FrumkinAdsorptionNetwork n m) (e : ℝ) :
    ContDiff ℝ 1 (frumkinVF N e) := by
  unfold frumkinVF frumkinForward frumkinReverse vacancy Matrix.mulVec dotProduct
  fun_prop

theorem segment_agree {W : V n → V n} (hW : LocallyLipschitz W) {z : V n}
    {a b : ℝ} {f g : ℝ → V n} (hf : IsForwardSolutionSegment W z f a)
    (hg : IsForwardSolutionSegment W z g b) :
    EqOn f g (Icc 0 (min a b)) := by
  let I := Icc (0:ℝ) (min a b)
  have sa : I ⊆ Icc 0 a := Icc_subset_Icc_right (min_le_left ..)
  have sb : I ⊆ Icc 0 b := Icc_subset_Icc_right (min_le_right ..)
  have cf : ContinuousOn f I := fun t ht => (hf.2 t (sa ht)).continuousWithinAt.mono sa
  have cg : ContinuousOn g I := fun t ht => (hg.2 t (sb ht)).continuousWithinAt.mono sb
  let C := f '' I ∪ g '' I
  have hc : IsCompact C := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨K,hK⟩ := hW.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  have nb {t u : ℝ} (ht : 0 ≤ t) (hu : t < u) : Icc 0 u ∈ 𝓝[≥] t :=
    mem_of_superset (Icc_mem_nhdsGE hu) (Icc_subset_Icc_left ht)
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => W) (s := fun _ => C) (fun _ _ => hK) cf _ _ cg _ _
    (hf.1.trans hg.1.symm)
  · intro t ht
    exact (hf.2 t (sa ⟨ht.1,ht.2.le⟩)).mono_of_mem_nhdsWithin (nb ht.1 (ht.2.trans_le (min_le_left ..)))
  · exact fun t ht => Or.inl ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩
  · intro t ht
    exact (hg.2 t (sb ⟨ht.1,ht.2.le⟩)).mono_of_mem_nhdsWithin (nb ht.1 (ht.2.trans_le (min_le_right ..)))
  · exact fun t ht => Or.inr ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩

theorem global_segment {W : V n → V n} {z : V n} {x : ℝ → V n}
    (h : IsGlobalForwardSolution W z x) (T : ℝ) : IsForwardSolutionSegment W z x T :=
  ⟨h.1.1,fun t ht => (h.1.2 t ht.1).mono (fun _ hu => hu.1)⟩

theorem bounded_global {W : V n → V n} (hW : LocallyLipschitz W)
    (lip : ∃ K, LipschitzWith K W) (bound : ∃ L : ℝ, ∀ x, ‖W x‖ ≤ L) (z : V n) :
    ∃ x, IsGlobalForwardSolution W z x := by
  obtain ⟨K,hK⟩ := lip
  obtain ⟨L,hL⟩ := bound
  let l : ℝ≥0 := ⟨L,(norm_nonneg (W z)).trans (hL z)⟩
  let H (t : ℝ) := |t|+1
  have hH (t : ℝ) : 0 < H t := by dsimp [H]; positivity
  have seg (t : ℝ) : ∃ x, IsForwardSolutionSegment W z x (H t) := by
    let a : ℝ≥0 := l * ⟨H t,(hH t).le⟩
    let t₀ : Icc (0:ℝ) (H t) := ⟨0,le_rfl,(hH t).le⟩
    have hpic : IsPicardLindelof (fun _ => W) t₀ z a 0 l K :=
      IsPicardLindelof.of_time_independent (fun x _ => hL x) hK.lipschitzOnWith (by simp [t₀,a,(hH t).le]; exact le_rfl)
    exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose X hs using seg
  let g := fun t => X t t
  refine ⟨g,(isGlobalForwardSolution_iff_ici W z g).2 ⟨(hs 0).1,?_⟩⟩
  intro t ht
  have htH : t < H t := by dsimp [H]; linarith [le_abs_self t]
  have nb' : Icc 0 (H t) ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htH)] with u hu hu'
    exact ⟨hu,hu'.le⟩
  have he : g =ᶠ[𝓝[Ici 0] t] X t := by
    filter_upwards [nb'] with u hu
    exact segment_agree hW (hs u) (hs t) ⟨hu.1,le_min (by dsimp [H]; linarith [le_abs_self u]) hu.2⟩
  exact ((hs t).2 t ⟨ht,htH.le⟩).mono_of_mem_nhdsWithin nb' |>.congr_of_eventuallyEq_of_mem he ht

theorem simplex_norm {x : V n} (hx : ReducedClosedSimplex x) : ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (hx.1 i)]
  have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hx.1 j) (Finset.mem_univ i)
  have hs := hx.2
  unfold vacancy at hs
  linarith

theorem continuation (N : FrumkinAdsorptionNetwork n m) (hm : 1 ≤ m) (e : ℝ)
    {z : V n} (hz : ReducedClosedSimplex z) : HasForwardContinuation (frumkinVF N e) z := by
  let bump : ContDiffBump (0 : V n) := ⟨2,3,by norm_num,by norm_num⟩
  let W := fun p => bump p • frumkinVF N e p
  have hs : ContDiff ℝ 1 W := bump.contDiff.smul (vf_smooth N e)
  have hc : HasCompactSupport W := bump.hasCompactSupport.smul_right
  obtain ⟨x,hx⟩ := bounded_global hs.locallyLipschitz (hs.lipschitzWith_of_hasCompactSupport hc (by norm_num))
    (hc.exists_bound_of_continuous hs.continuous) z
  have hin (y : V n) (hy : ReducedClosedSimplex y) : y ∈ ball 0 2 := by
    rw [mem_ball, dist_zero_right]; linarith [simplex_norm hy]
  have hag : EqOn W (frumkinVF N e) (ball 0 2) := by
    intro y hy
    dsimp [W]; rw [bump.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul]
  have inv := invariant_near N hm e isOpen_ball hin hag hz hx
  have htrue : IsGlobalForwardSolution (frumkinVF N e) z x := by
    apply (isGlobalForwardSolution_iff_ici ..).2
    refine ⟨hx.1.1,fun t ht => ?_⟩
    rw [← hag (hin _ (inv t ht))]
    exact hx.1.2 t ht
  refine ⟨⟨x,htrue⟩,fun T _ y hy => ⟨x,htrue,?_⟩⟩
  simpa using segment_agree (vf_smooth N e).locallyLipschitz (global_segment htrue T) hy

end

/-! ## Global convergence and uniqueness of the stationary current -/

section

theorem frumkin_network_global_convergence {n m : ℕ} (N : FrumkinAdsorptionNetwork n m) (hm : 1 ≤ m)
    (hg : FrumkinMonostableMatrix N.G) (e : ℝ) :
    (∃! star, ReducedOpenSimplex star ∧ frumkinVF N e star = 0) ∧
    (∃ star, ReducedOpenSimplex star ∧
      UniquelyGloballyConvergesTo {θ | ReducedClosedSimplex θ} (frumkinVF N e) star) ∧
    (∀ z, ReducedClosedSimplex z → ∀ x,
      IsGlobalForwardSolution (frumkinVF N e) z x → ∀ t ≥ 0, ReducedClosedSimplex (x t)) ∧
    (∃! j : ℝ, ∃ star, ReducedOpenSimplex star ∧ frumkinVF N e star=0 ∧ frumkinCurrent N e star=j) := by
  obtain ⟨star,hs,hzero,hu,hconv⟩ := all_converge N hm e hg
  refine ⟨⟨star,⟨hs,hzero⟩, fun y hy => hu y hy.1 hy.2⟩,⟨star,hs,?_,?_⟩,
    (fun _ hz _ hx => invariant N hm e hz hx),⟨frumkinCurrent N e star,?_,?_⟩⟩
  · exact ⟨⟨fun i => (hs.1 i).le,hs.2.le⟩,hzero,fun z hz =>
      ⟨continuation N hm e hz,hconv z hz⟩⟩
  · intro z hz x y hx hy t ht
    have h := segment_agree (vf_smooth N e).locallyLipschitz (global_segment hx t) (global_segment hy t)
    exact h ⟨ht,le_min le_rfl le_rfl⟩
  · exact ⟨star,hs,hzero,rfl⟩
  · rintro j ⟨y,hy,he,hj⟩
    rw [← hj,hu y hy he]

end

end
end Papers.FrumkinMultistationarity.Monostability
