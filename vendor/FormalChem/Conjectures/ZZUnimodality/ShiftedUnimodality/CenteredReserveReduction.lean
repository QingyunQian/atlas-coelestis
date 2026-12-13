import Conjectures.ZZUnimodality.ShiftedUnimodality.CenteredTails

namespace ZZUnimodalityProof
noncomputable section

def band (t A : ℝ) : Prop :=
  (1 ≤ t ∧ t ≤ 9/5 ∧ A = 18/25) ∨ (9/5 ≤ t ∧ t ≤ 2 ∧ A = 3/5) ∨
  (2 ≤ t ∧ t ≤ 43/20 ∧ A = 13/25) ∨ (43/20 ≤ t ∧ t ≤ 23/10 ∧ A = 23/50) ∨
  (23/10 ≤ t ∧ t ≤ 49/20 ∧ A = 12/25) ∨ (49/20 ≤ t ∧ t ≤ 13/5 ∧ A = 7/16) ∨
  (13/5 ≤ t ∧ t ≤ 10/3 ∧ A = 3/7)

theorem band_B_minimum {t A : ℝ} (ha : band t A) : 902/7875 ≤ B A t := by
  unfold band at ha
  rcases ha with a|a|a|a|a|a|a <;> obtain ⟨hl,_,rfl⟩ := a <;>
    have ht : 0 < t := by linarith
  all_goals unfold B c h; field_simp; nlinarith

theorem band_bounds {t A : ℝ} (ha : band t A) :
    0 < t ∧ t ≤ 10/3 ∧ 1/12 ≤ B A t ∧ B A t ≤ A := by
  have lower := band_B_minimum ha
  unfold band at ha
  rcases ha with a|a|a|a|a|a|a <;> obtain ⟨hl,hu,rfl⟩ := a <;>
    have ht : 0 < t := by linarith
  all_goals
    refine ⟨ht, by linarith, ?_, ?_⟩
    · linarith only [lower]
    · unfold B c h; have e : 0 < 1/(1+t) := by positivity
      linarith

def message (t g : ℝ) := t*Real.exp (-g)/(1+t*Real.exp (-g))

/-- The bounded-domain obligation, with the feasibility restriction z ≥ x. -/
def BoxCertificateHolds : Prop := ∀ t A g L v : ℝ, band t A →
  0 ≤ g → g ≤ 512 → 0 ≤ L → L ≤ 10 → 1/2 ≤ v → v ≤ 1 →
  let x := message t g
  let k := L/ell x
  let r := t*Real.exp (-L)
  x ≤ k*x → ScalarCriterion A (B A t) (1/(1+r)) (k*x) r k x (v*g)

private abbrev S {α : Type} (l : List α) (f : α → ℝ) := (l.map f).sum

private theorem sum_linear {α : Type} (l : List α) (u v : ℝ) (f g w : α → ℝ)
    (step : ∀ a ∈ l, u*f a+v*g a ≤ w a) :
    u*S l f + v*S l g ≤ S l w := by
  induction l with
  | nil => simp [S]
  | cons a l ih =>
    simp only [S,List.map_cons,List.sum_cons] at *
    linarith only [ih (fun b hb => step b (List.mem_cons_of_mem _ hb)), step a List.mem_cons_self]

private theorem sum_mono {α : Type} {l : List α} {f g : α → ℝ}
    (hfg : ∀ a ∈ l, f a ≤ g a) : S l f ≤ S l g := by
  simpa using sum_linear l 1 0 f f g (by simpa using hfg)

private theorem sum_nn {α : Type} {l : List α} {f : α → ℝ}
    (hf : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ S l f := by
  simpa using sum_linear l 0 0 f f f (by simpa using hf)

private theorem term_le_sum {α : Type} {l : List α} {f : α → ℝ}
    (hf : ∀ a ∈ l, 0 ≤ f a) {i : α} (hi : i ∈ l) : f i ≤ S l f := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    have hn := fun b hb => hf b (List.mem_cons_of_mem a hb)
    simp only [S,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with e|e
    · subst i; linarith [sum_nn hn]
    · linarith [ih hn e,hf a List.mem_cons_self]

def load (t : ℝ) (F : RForest) := S F (fun a => ell (occupancy t a))
def weight (t : ℝ) (F : RForest) := S F (occupancy t)

private theorem odds_load {t : ℝ} (ht : 0 < t) (F : RForest) :
    odds t (.node F) = t*Real.exp (-load t F) := by
  rw [odds_node ht]
  congr 1
  induction F with
  | nil => simp [load,S]
  | cons a l ih =>
    simp only [load,S,List.map_cons,List.sum_cons,neg_add, Real.exp_add,List.prod_cons] at *
    rw [ih]; simp [ell, Real.exp_log (sub_pos.mpr (occupancy_bounds ht a).2)]

private theorem load_nn {t : ℝ} (ht : 0 < t) (F : RForest) : 0 ≤ load t F :=
  sum_nn (fun a _ => neg_nonneg.mpr (Real.log_nonpos
    (sub_nonneg.mpr (occupancy_bounds ht a).2.le) (by linarith [(occupancy_bounds ht a).1])))

private theorem node_message {t : ℝ} (ht : 0 < t) (T : RTree) :
    occupancy t T = message t (load t (children T)) := by
  cases T with | node F => rw [occupancy_odds ht, odds_load ht]; rfl

theorem load_log_odds {t : ℝ} (ht : 0 < t) (a : RTree) :
    load t (children a) = Real.log (t*(1-occupancy t a)/occupancy t a) := by
  let g := load t (children a)
  have exp := Real.exp_pos (-g)
  have den : 0 < 1+t*Real.exp (-g) := by positivity
  have ratio : t*(1-occupancy t a)/occupancy t a = Real.exp g := by
    rw [node_message ht]; change t*(1-message t g)/message t g = _
    unfold message; rw [Real.exp_neg]; field_simp; ring
  rw [ratio,Real.log_exp]

theorem occupancy_cap {t : ℝ} (ht : 0 < t) (htu : t ≤ 10/3) (a : RTree) :
    occupancy t a ≤ 10/13 := by
  rw [node_message ht]; unfold message
  have e : Real.exp (-load t (children a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (load_nn ht _))
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left e ht.le]

theorem weight_bounds {t : ℝ} (ht : 0 < t) (htu : t ≤ 10/3) (F : RForest) :
    load t F/2 ≤ weight t F ∧ weight t F ≤ load t F := by
  have h₀ a := log_bounds (occupancy_bounds ht a).1.le (occupancy_cap ht htu a)
  refine ⟨?_, sum_mono (fun a _ => (h₀ a).1)⟩
  have e := sum_linear F (1/2) 0 (fun a => ell (occupancy t a)) (occupancy t) (occupancy t)
    (fun a _ => by linarith [(h₀ a).2])
  simpa [load,weight,div_eq_inv_mul] using e

def Centered (t A : ℝ) (a : RTree) : Prop :=
  occupancy t a*(B A t+c*(difference t a-h)^2) ≤ reserve t A (indepPoly a)

theorem grandchild_bound {t A : ℝ} (ht : 0 < t) (a : RTree)
    (ih : ∀ b ∈ children a, Centered t A b) :
    let W := weight t (children a)
    B A t*W+c/W*(1-difference t a-h*W)^2 ≤ reserve t A (deletedPoly a) := by
  cases a with | node F =>
    change ∀ b ∈ F, Centered t A b at ih
    let W := weight t F
    let u := S F (fun b => occupancy t b*difference t b)
    let v := (u-h*W)/W
    let B₀ := B A t
    have e := sum_linear F (B₀+c*(-2*h*v-v^2)) (2*c*v) (occupancy t)
      (fun b => occupancy t b*difference t b) (fun b => reserve t A (indepPoly b))
      (fun b hb => by
        apply le_trans _ (ih b hb)
        have := mul_nonneg (occupancy_bounds ht b).1.le (sq_nonneg (difference t b-h-v))
        dsimp only [B₀]; linear_combination (norm := (ring_nf; norm_num)) c * this)
    change (B₀+c*(-2*h*v-v^2))*W + (2*c*v)*u ≤ _ at e
    rw [deleted_reserve ht]
    simp only [children,difference_node ht]
    change B₀*W+c/W*(1-(1-u)-h*W)^2 ≤ _
    apply le_trans _ e
    by_cases w : W=0
    · simp [w,v]
    · apply le_of_eq; dsimp only [v]; field_simp; ring

private theorem zero_weight {t : ℝ} (ht : 0 < t) (a : RTree)
    (hw : weight t (children a) = 0) : difference t a = 1 := by
  cases a with
  | node F =>
    cases F with
    | nil => simp [difference_node ht]
    | cons b F =>
      change occupancy t b + S F (occupancy t) = 0 at hw
      linarith [(occupancy_bounds ht b).1, sum_nn (l := F) (f := occupancy t) (fun a _ => (occupancy_bounds ht a).1.le)]

theorem zero_weight_laws {t A : ℝ} (ht : 0 < t) (a : RTree)
    (hw : weight t (children a) = 0) :
    difference t a = 1 ∧ reserve t A (deletedPoly a) = 0 := by
  refine ⟨zero_weight ht a hw, ?_⟩
  cases a with | node F =>
    cases F with
    | nil => simp [deleted_reserve ht]
    | cons b F =>
      change occupancy t b + S F (occupancy t) = 0 at hw
      linarith [(occupancy_bounds ht b).1, sum_nn (l := F) (f := occupancy t) (fun a _ => (occupancy_bounds ht a).1.le)]

/-- A supporting line for Q at the actual weighted mean proves Jensen for
arbitrary (including repeated or nonisomorphic) branches. -/
theorem weighted_quadratic {α : Type} (l : List α) (w d : α → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hw : ∀ a ∈ l, 0 ≤ w a) (norm : S l w = 1) :
    Q s (S l (fun a => w a*d a)) ≤ S l (fun a => w a*Q s (d a)) := by
  let u := S l (fun a => w a*d a)
  let b := 2*(s*(u-1)+c*(u-(1-h)))
  have e := sum_linear l (Q s u-b*u) b w (fun a => w a*d a) (fun a => w a*Q s (d a))
    (fun a ha => by
      have nn := mul_nonneg (hw a ha) (mul_nonneg (by dsimp [c]; linarith : 0 ≤ s+c) (sq_nonneg (d a-u)))
      dsimp only [b,Q]; nlinarith only [nn])
  change _ * S l w + b*u ≤ _ at e
  rw [norm] at e
  change Q s u ≤ _
  linarith only [e]

private theorem sum_add {α : Type} (l : List α) (f g : α → ℝ) :
    S l (fun a => f a+g a) = S l f + S l g := by
  induction l with
  | nil => simp [S]
  | cons a l ih => simp only [S,List.map_cons,List.sum_cons] at *; linarith

private theorem sum_scale {α : Type} (l : List α) (u : ℝ) (f : α → ℝ) :
    S l (fun a => u*f a) = u*S l f := by
  induction l with
  | nil => simp [S]
  | cons a l ih => simp only [S,List.map_cons,List.sum_cons] at *; linarith

theorem scaled_occupancy_bounds {t : ℝ} (ht : 0 < t) (htu : t ≤ 10/3)
    (F : RForest) (a : RTree) (ha : a ∈ F) :
    let x := occupancy t a
    let L := load t F
    let k := L/ell x
    1 ≤ k ∧ L/2 ≤ k*x ∧ k*x ≤ L := by
  let x := occupancy t a
  let L := load t F
  let k := L/ell x
  have hx : 0 < x := (occupancy_bounds ht a).1
  have he := log_bounds hx.le (occupancy_cap ht htu a)
  have hp := hx.trans_le he.1
  have leL : ell x ≤ L := term_le_sum (l := F) (f := fun b => ell (occupancy t b))
    (fun b _ => (occupancy_bounds ht b).1.le.trans (log_bounds (occupancy_bounds ht b).1.le
      (occupancy_cap ht htu b)).1) ha
  have hk : 1 ≤ k := (one_le_div hp).2 leL
  have kL : k*ell x=L := div_mul_cancel₀ _ hp.ne'
  have hk₀ : 0 ≤ k := by linarith
  exact ⟨hk,by linarith only [kL,mul_le_mul_of_nonneg_left he.2 hk₀],
    by linarith only [kL,mul_le_mul_of_nonneg_left he.1 hk₀]⟩

private theorem child_step {t A : ℝ} (box : BoxCertificateHolds) (band' : band t A)
    (F : RForest) (a : RTree) (ha : a ∈ F) :
    let L := load t F
    let x := occupancy t a
    let k := L/ell x
    let r := t*Real.exp (-L)
    SingleChild A (B A t) (1/(1+r)) (k*x) r k (weight t (children a)) (difference t a) := by
  obtain ⟨ht,htu,hB,hAB⟩ := band_bounds band'
  let L := load t F
  let x := occupancy t a
  let k := L/ell x
  let g := load t (children a)
  let W := weight t (children a)
  let r := t*Real.exp (-L)
  have hx : 0 < x := (occupancy_bounds ht a).1
  obtain ⟨hk,hzl,hzu⟩ := scaled_occupancy_bounds ht htu F a ha
  change 1 ≤ k at hk
  change L/2 ≤ k*x at hzl
  change k*x ≤ L at hzu
  have hk₀ : 0 < k := by linarith
  have hL : 0 < L := lt_of_lt_of_le (mul_pos hk₀ hx) hzu
  have hr : 0 < r := mul_pos ht (Real.exp_pos _)
  have hs : 0 < 1/(1+r) := by positivity
  have hg : 0 ≤ g := load_nn ht _
  have hw := weight_bounds ht htu (children a)
  change g/2 ≤ W ∧ W ≤ g at hw
  have hW : 0 ≤ W := by linarith [hw.1]
  change SingleChild A (B A t) (1/(1+r)) (k*x) r k W (difference t a)
  by_cases hl : 10 ≤ L
  · exact large_L_single ht htu hB hAB hl hzl hzu hk₀.le hW
  apply scalar_implies_single hs hx hr hk₀ hW (zero_weight ht a)
  have xm : x = message t g := node_message ht a
  by_cases hg' : 512 ≤ g
  · have xu : x ≤ t*Real.exp (-g) := by
      rw [xm,message,div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (t*Real.exp (-g))]
    exact large_g_scalar hg' ht htu (le_of_not_ge hl) hzu hx xu hr hk rfl hw.1 hw.2 hB hAB
  · obtain ⟨v,hv₁,hv₂,hv⟩ : ∃ v : ℝ, 1/2 ≤ v ∧ v ≤ 1 ∧ v*g=W := by
      rcases hg.eq_or_lt with e|e
      · refine ⟨1, by norm_num, le_rfl, ?_⟩; linarith [hw.1,hw.2]
      · exact ⟨W/g, (le_div_iff₀ e).2 (by linarith [hw.1]), (div_le_one e).2 hw.2,
          div_mul_cancel₀ _ e.ne'⟩
    have hb := box t A g L v band' hg (le_of_not_ge hg') hL.le (le_of_not_ge hl) hv₁ hv₂
    dsimp only at hb
    rw [← xm, hv] at hb
    exact hb (by change x ≤ k*x; nlinarith [mul_le_mul_of_nonneg_right hk hx.le])

private theorem centered_node {t A : ℝ} (box : BoxCertificateHolds) (band' : band t A)
    (F : RForest) (ih : ∀ a ∈ F, Centered t A a ∧ ∀ b ∈ children a, Centered t A b) :
    Centered t A (.node F) := by
  obtain ⟨ht,htu,hB,_⟩ := band_bounds band'
  by_cases empty : F = []
  · subst F
    obtain ⟨_,p,d,R⟩ := leaf_laws (A := A) ht
    unfold Centered; rw [p,d,R]; unfold B; ring_nf; rfl
  let L := load t F
  let r := t*Real.exp (-L)
  let s := 1/(1+r)
  let p := occupancy t (.node F)
  let x := occupancy t
  let d := difference t
  let w := fun a => (1/L)*ell (x a)
  let k := fun a => L/ell (x a)
  let R := fun a => reserve t A (indepPoly a)
  let Rm := fun a => reserve t A (deletedPoly a)
  let B₀ := B A t
  have ℓpos (a : RTree) : 0 < ell (x a) := (occupancy_bounds ht a).1.trans_le
    (log_bounds (occupancy_bounds ht a).1.le (occupancy_cap ht htu a)).1
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil F empty
  have hL : 0 < L := (ℓpos a).trans_le (term_le_sum (f := fun a => ell (x a)) (fun a _ => (ℓpos a).le) ha)
  have hr : 0 < r := mul_pos ht (Real.exp_pos _)
  have hs : 0 < s := by dsimp [s]; positivity
  have hp : 0 < p := (occupancy_bounds ht _).1
  have pr : p = r/(1+r) := (occupancy_odds ht _).trans (by rw [odds_load ht])
  have sp : 1-p=s := by rw [pr]; dsimp [s]; field_simp; ring
  have spr : p*(1/r)=1-p := by rw [sp,pr]; dsimp [s]; field_simp
  have norm : S F w = 1 := by
    dsimp only [w]; rw [sum_scale]; change (1/L)*L=1; field_simp
  have wk a : w a*k a=1 := by dsimp [w,k]; field_simp [(ℓpos a).ne']
  have wp a : 0 ≤ w a := mul_nonneg (by positivity) (ℓpos a).le
  let u := S F (fun a => x a*d a)
  have wsum : S F (fun a => w a*(k a*x a*d a)) = u := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _; rw [← mul_assoc, ← mul_assoc, wk, one_mul]
  have jensen := weighted_quadratic F w (fun a => k a*x a*d a) hs.le (fun a _ => wp a) norm
  rw [wsum] at jensen
  have ub : S F (fun a => w a*Q s (k a*x a*d a)) ≤
      S F (fun a => (A-B₀)*w a+(1/r)*R a+Rm a) := by
    apply sum_mono
    intro a ha
    let W := weight t (children a)
    have step := child_step box band' F a ha
    change Q s (k a*x a*d a) ≤ A-B₀+(k a*x a/r)*(B₀+c*(d a-h)^2)+k a*B₀*W+
      k a*c/W*(d a-(1-h*W))^2 at step
    have child := (ih a ha).1
    change x a*(B₀+c*(d a-h)^2) ≤ R a at child
    have grand := grandchild_bound ht a (ih a ha).2
    change B₀*W+c/W*(1-d a-h*W)^2 ≤ Rm a at grand
    have e : Q s (k a*x a*d a) ≤ A-B₀+k a*((1/r)*R a+Rm a) := by
      have kpos : 0 ≤ k a := div_nonneg hL.le (ℓpos a).le
      have e₁ := mul_le_mul_of_nonneg_left child (div_nonneg kpos hr.le)
      have e₂ := mul_le_mul_of_nonneg_left grand kpos
      linear_combination (norm := (ring_nf; norm_num)) step + e₁ + e₂
    calc
      _ ≤ w a*(A-B₀+k a*((1/r)*R a+Rm a)) := mul_le_mul_of_nonneg_left e (wp a)
      _ = _ := by rw [mul_add, ← mul_assoc, wk, one_mul]; ring
  rw [sum_add, sum_add, sum_scale F (A-B₀) w, sum_scale F (1/r) R, norm, mul_one] at ub
  have j := mul_le_mul_of_nonneg_left (jensen.trans ub) hp.le
  have fm := reserve_node (A := A) ht F
  change reserve t A (indepPoly (.node F)) = A*p+(1-p)*S F R+p*S F Rm-p*(1-p)*(d (.node F))^2 at fm
  have fd : d (.node F) = 1-u := difference_node ht F
  change p*(B₀+c*(d (.node F)-h)^2) ≤ _
  rw [fm, fd, sp]
  unfold Q at j
  rw [mul_add, mul_add, mul_add, ← mul_assoc p (1/r), spr, sp] at j
  linarith only [j]

theorem centered_tree_of_box_certificate (box : BoxCertificateHolds) {t A : ℝ}
    (ha : band t A) (T : RTree) : Centered t A T := by
  match T with
  | .node F =>
    apply centered_node box ha
    intro a ha'
    refine ⟨centered_tree_of_box_certificate box ha a, ?_⟩
    cases a with
    | node cs =>
      intro b hb
      exact centered_tree_of_box_certificate box ha b
termination_by sizeOf T
decreasing_by
  · exact Nat.lt_trans (List.sizeOf_lt_of_mem ha') (by simp_wf)
  · change b ∈ cs at hb
    have h₁ := List.sizeOf_lt_of_mem hb
    have h₂ := List.sizeOf_lt_of_mem ha'
    have h₃ : sizeOf cs < sizeOf (RTree.node cs) := by simp_wf
    exact Nat.lt_trans (Nat.lt_trans (Nat.lt_trans h₁ h₃) h₂) (by simp_wf)

theorem centered_reserve_of_box_certificate (box : BoxCertificateHolds) {t A : ℝ}
    (ha : band t A) (F : RForest) :
    variance t (forestPoly F) ≤ A*mean t (forestPoly F) := by
  obtain ⟨ht,_,hB,_⟩ := band_bounds ha
  have h := sum_nn (l := F) (f := fun a => reserve t A (indepPoly a)) (fun a _ => by
    apply le_trans _ (centered_tree_of_box_certificate box ha a)
    apply mul_nonneg (occupancy_bounds ht a).1.le
    linarith [mul_nonneg (by norm_num [c] : 0 ≤ c) (sq_nonneg (difference t a-h))])
  unfold S at h
  rw [← forest_reserve ht] at h
  unfold reserve at h; linarith

end
end ZZUnimodalityProof
