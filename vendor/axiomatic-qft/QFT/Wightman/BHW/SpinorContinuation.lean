import QFT.Wightman.Framework
import QFT.Wightman.ExtendedTube
import Math.SCV.DistributionEOW
import Math.SCV.HolomorphicExtension

namespace QFT

open Geometry Geometry.MatrixAnalysis
open Complex Topology Filter Set
open scoped Matrix MatrixNormed

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def vector_bhw_diff (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (n : ℕ) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι)
    (x : Fin 6 → ℂ) : ℂ :=
  let Λ := local_chart x
  let A := sl2c_chart_invFun (local_chart_e x).1
  let B := sl2c_chart_invFun (local_chart_e x).2
  E.H n α (Λ • z) - ∑ β : Fin n → ι, (∏ i, R.σ (A, B) (α i) (β i)) * E.H n β z

lemma finset_sum_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (x : E)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun e => ∑ i ∈ s, f i e) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | insert a s ha ih =>
    have h_eq : (fun e => ∑ i ∈ insert a s, f i e) = fun e => f a e + ∑ i ∈ s, f i e := by
      ext e
      exact Finset.sum_insert ha
    rw [h_eq]
    apply AnalyticAt.add
    · exact hf a (Finset.mem_insert_self a s)
    · apply ih
      intro i hi
      exact hf i (Finset.mem_insert_of_mem hi)

lemma fintype_sum_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] (f : ι → E → ℂ) (x : E)
    (hf : ∀ i, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun e => ∑ i : ι, f i e) x := by
  classical
  exact finset_sum_analyticAt Finset.univ f x (fun i _ => hf i)

lemma fintype_prod_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] (f : ι → E → ℂ) (x : E)
    (hf : ∀ i, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun e => ∏ i : ι, f i e) x := by
  classical
  let s := (Finset.univ : Finset ι)
  have h_prod : AnalyticAt ℂ (fun e => ∏ i ∈ s, f i e) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact analyticAt_const
    | insert a s ha ih =>
      have h_eq : (fun e => ∏ i ∈ insert a s, f i e) = fun e => f a e * ∏ i ∈ s, f i e := by
        ext e
        exact Finset.prod_insert ha
      rw [h_eq]
      exact AnalyticAt.mul (hf a) ih
  exact h_prod

lemma mvPolynomial_eval_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {σ : Type*} (P : MvPolynomial σ ℂ)
    (f : σ → E → ℂ) (x : E) (hf : ∀ i, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun e => MvPolynomial.eval (fun i => f i e) P) x := by
  apply MvPolynomial.induction_on P
  · intro c
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  · intro p q hp hq
    simp only [map_add]
    exact AnalyticAt.add hp hq
  · intro p n hp
    simp only [map_mul, MvPolynomial.eval_X]
    exact AnalyticAt.mul hp (hf n)

lemma rep_sigma_analytic (R : HolomorphicLorentzRep ι) (α β : ι) :
    AnalyticAt ℂ (fun x : Fin 6 → ℂ =>
      let A := sl2c_chart_invFun (local_chart_e x).1
      let B := sl2c_chart_invFun (local_chart_e x).2
      R.σ (A, B) α β) 0 := by
  rcases R.polynomial α β with ⟨P, hP⟩
  have h_eq : (fun x : Fin 6 → ℂ =>
      let A := sl2c_chart_invFun (local_chart_e x).1
      let B := sl2c_chart_invFun (local_chart_e x).2
      R.σ (A, B) α β) = fun x => MvPolynomial.eval (fun i =>
        Sum.elim (fun a => (sl2c_chart_invFun (local_chart_e x).1).1 a.1 a.2)
          (fun a => (sl2c_chart_invFun (local_chart_e x).2).1 a.1 a.2) i) P := by
    ext x
    exact hP (sl2c_chart_invFun (local_chart_e x).1, sl2c_chart_invFun (local_chart_e x).2)
  rw [h_eq]
  apply mvPolynomial_eval_analyticAt
  intro i
  rcases i with a | a
  · have h1 : AnalyticAt ℂ (fun x => (local_chart_e x).1) 0 :=
      ContinuousLinearMap.analyticAt
        (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) ∘L
          local_chart_e.toContinuousLinearMap) 0
    have h2 := sl2c_chart_invFun_analytic
    have h0 : (local_chart_e 0).1 = 0 := by ext i; simp [local_chart_e]
    have hA : AnalyticAt ℂ (fun x => (sl2c_chart_invFun (local_chart_e x).1).1) 0 :=
      AnalyticAt.comp (g := fun a => (sl2c_chart_invFun a).1)
        (f := fun x => (local_chart_e x).1) (h0 ▸ h2) h1
    exact analyticAt_matrix_elem hA a.1 a.2
  · have h1 : AnalyticAt ℂ (fun x => (local_chart_e x).2) 0 :=
      ContinuousLinearMap.analyticAt
        (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) ∘L
          local_chart_e.toContinuousLinearMap) 0
    have h2 := sl2c_chart_invFun_analytic
    have h0 : (local_chart_e 0).2 = 0 := by ext i; simp [local_chart_e]
    have hB : AnalyticAt ℂ (fun x => (sl2c_chart_invFun (local_chart_e x).2).1) 0 :=
      AnalyticAt.comp (g := fun a => (sl2c_chart_invFun a).1)
        (f := fun x => (local_chart_e x).2) (h0 ▸ h2) h1
    exact analyticAt_matrix_elem hB a.1 a.2

lemma vector_bhw_diff_analytic (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (n : ℕ) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (α : Fin n → ι) :
    AnalyticAt ℂ (vector_bhw_diff R W E n z α) 0 := by
  have h1 : AnalyticAt ℂ (fun x => E.H n α (local_chart x • z)) 0 := by
    have h_an_on := E.analytic n α
    have hU : forward_tube_n n ∈ 𝓝 z := (forward_tube_n_isOpen n).mem_nhds hz
    have h_an_at := h_an_on.analyticAt hU
    exact local_chart_analytic n (E.H n α) z h_an_at
  have h2 : AnalyticAt ℂ (fun x => ∑ β : Fin n → ι,
      (∏ i, R.σ (sl2c_chart_invFun (local_chart_e x).1,
        sl2c_chart_invFun (local_chart_e x).2) (α i) (β i)) * E.H n β z) 0 := by
    apply fintype_sum_analyticAt
    intro β
    apply AnalyticAt.mul
    · apply fintype_prod_analyticAt
      intro i
      exact rep_sigma_analytic R (α i) (β i)
    · exact analyticAt_const
  exact AnalyticAt.sub h1 h2

lemma vector_bhw_diff_eq_zero_on_real (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) (α : Fin n → ι) (x : Fin 6 → ℝ)
    (h_tube : local_chart (fun i => (x i : ℂ)) • z ∈ forward_tube_n n) :
    vector_bhw_diff R W E n z α (fun i => (x i : ℂ)) = 0 := by
  dsimp [vector_bhw_diff]
  let x_c := fun i => (x i : ℂ)
  let A := sl2c_chart_invFun (local_chart_e x_c).1
  let B := sl2c_chart_invFun (local_chart_e x_c).2
  have hB : B = sl2c_conj A := by
    have h_B1 : B.1 = Matrix.map A.1 star := local_chart_B_eq_map_conj x
    apply Subtype.ext
    exact h_B1
  have h_cov' := h_cov n A z hz
  have h_Lam : local_chart x_c = spinorPhi (A, B) := by rfl
  have h_Lam' : local_chart x_c = spinorPhi (A, sl2c_conj A) := by rw [h_Lam, hB]
  have h_tube' : spinorPhi (A, sl2c_conj A) • z ∈ forward_tube_n n := by
    rw [← h_Lam']
    exact h_tube
  specialize h_cov' h_tube' α
  rw [h_Lam']
  rw [h_cov']
  have h_eq_sum : ∑ β : Fin n → ι, (∏ i : Fin n, R.rep A (α i) (β i)) * E.H n β z =
      ∑ β : Fin n → ι, (∏ i : Fin n, R.σ (A, B) (α i) (β i)) * E.H n β z := by
    apply Finset.sum_congr rfl
    intro β _
    have h_rep : ∀ i, R.rep A (α i) (β i) = R.σ (A, B) (α i) (β i) := by
      intro i
      have hd : R.rep A (α i) (β i) = R.σ (A, sl2c_conj A) (α i) (β i) := by rfl
      rw [hd, ← hB]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact h_rep i
  rw [h_eq_sum]
  exact sub_self _

lemma local_chart_action_continuous (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    ContinuousAt (fun x : Fin 6 → ℂ => local_chart x • z) 0 := by
  have h_act_an : AnalyticAt ℂ (fun x => (local_chart x) • z) 0 := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    have H2 : (fun x => ((local_chart x) • z) i j) =
        fun x => ∑ k : Fin 4, (local_chart x).1.1 j k * z i k := by
      ext x
      rfl
    rw [H2]
    apply fintype_sum_analyticAt
    intro k
    apply AnalyticAt.mul
    · exact analyticAt_matrix_elem4 local_chart_matrix_analytic j k
    · exact analyticAt_const
  exact h_act_an.continuousAt

lemma vector_bhw_diff_eq_zero_near_zero (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) (α : Fin n → ι) :
    ∀ᶠ x in 𝓝 (0 : Fin 6 → ℂ), vector_bhw_diff R W E n z α x = 0 := by
  have hF_analytic : AnalyticAt ℂ (vector_bhw_diff R W E n z α) 0 :=
    vector_bhw_diff_analytic R W E n z hz α
  have hG_analytic : AnalyticAt ℂ (fun _ : Fin 6 → ℂ => (0 : ℂ)) 0 := analyticAt_const
  let my_ofRealN : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℂ) :=
    ContinuousLinearMap.pi (fun i =>
      ContinuousLinearMap.comp Complex.ofRealCLM (ContinuousLinearMap.proj i))
  have h_ofReal : ∀ x : Fin 6 → ℝ, my_ofRealN x = (fun i => (x i : ℂ)) := fun _ => rfl
  have h_cont_R :
      ContinuousAt (fun x : Fin 6 → ℝ => local_chart (fun i => (x i : ℂ)) • z) 0 := by
    have h_comp : (fun x : Fin 6 → ℝ => local_chart (fun i => (x i : ℂ)) • z) =
        (fun x => local_chart x • z) ∘ my_ofRealN := rfl
    rw [h_comp]
    apply ContinuousAt.comp
    · exact local_chart_action_continuous n z
    · exact my_ofRealN.continuous.continuousAt
  have h_tube_nhds :
      ∀ᶠ x : Fin 6 → ℝ in 𝓝 0, local_chart (fun i => (x i : ℂ)) • z ∈ forward_tube_n n := by
    have h_open := forward_tube_n_isOpen n
    have hz0 : (fun i => ((0 : Fin 6 → ℝ) i : ℂ)) = 0 := by ext i; simp
    have h0 : local_chart (fun i => ((0 : Fin 6 → ℝ) i : ℂ)) • z = z := by
      rw [hz0]
      have h1 : local_chart 0 = 1 := local_chart_zero
      rw [h1]
      exact one_smul _ z
    have hz_nhds : forward_tube_n n ∈ 𝓝 z := h_open.mem_nhds hz
    have h0' : (fun (x : Fin 6 → ℝ) => local_chart (fun i => (x i : ℂ)) • z) 0 = z := h0
    have hz_nhds' :
        forward_tube_n n ∈
          𝓝 ((fun (x : Fin 6 → ℝ) => local_chart (fun i => (x i : ℂ)) • z) 0) := by
      rw [h0']
      exact hz_nhds
    exact h_cont_R.preimage_mem_nhds hz_nhds'
  have h_real_eq :
      ∀ᶠ x : Fin 6 → ℝ in 𝓝 0, vector_bhw_diff R W E n z α (fun i => (x i : ℂ)) = 0 := by
    apply Filter.Eventually.mono h_tube_nhds
    intro x hx
    exact vector_bhw_diff_eq_zero_on_real R W E h_cov n z hz α x hx
  have h_real_eq2 : ∀ᶠ x : Fin 6 → ℝ in 𝓝 0,
      vector_bhw_diff R W E n z α (my_ofRealN x) = (fun _ => (0 : ℂ)) (my_ofRealN x) := by
    apply Filter.Eventually.mono h_real_eq
    intro x hx
    rw [h_ofReal]
    exact hx
  exact Analysis.analytic_nhds_eq_of_real_eq_N (vector_bhw_diff R W E n z α) (fun _ => 0) 0
    my_ofRealN h_ofReal hF_analytic hG_analytic h_real_eq2

lemma sum_prod_S_eq_H (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) (α : Fin n → ι) :
    E.H n α z = ∑ β : Fin n → ι, (∏ i, R.σ (-1, -1) (α i) (β i)) * E.H n β z := by
  have hz_inv : spinorPhi ((-1 : SL2C), sl2c_conj (-1 : SL2C)) • z ∈ forward_tube_n n := by
    have h_conj : sl2c_conj (-1 : SL2C) = -1 := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2c_conj]
    rw [h_conj]
    have h_spinor : spinorPhi ((-1 : SL2C), (-1 : SL2C)) = 1 := by
      have h := Geometry.PolarDecomposition.spinorPhi_neg_neg (1 : SL2C) (1 : SL2C)
      rw [h]; exact map_one spinorPhi
    rw [h_spinor]
    have e : (1 : SpecialSpecialComplexLorentzGroup) • z = z := one_smul _ z
    rw [e]
    exact hz
  have h_cov_apply := h_cov n (-1) z hz hz_inv α
  have h_conj : sl2c_conj (-1 : SL2C) = -1 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2c_conj]
  rw [h_conj] at h_cov_apply
  have h_spinor : spinorPhi ((-1 : SL2C), (-1 : SL2C)) = 1 := by
    have h := Geometry.PolarDecomposition.spinorPhi_neg_neg (1 : SL2C) (1 : SL2C)
    rw [h]; exact map_one spinorPhi
  rw [h_spinor] at h_cov_apply
  have h_one_smul : (1 : SpecialSpecialComplexLorentzGroup) • z = z := one_smul _ _
  rw [h_one_smul] at h_cov_apply
  have h_rep : R.rep (-1) = R.σ (-1, -1) := by
    rw [HolomorphicLorentzRep.rep_apply, h_conj]
  simp_rw [h_rep] at h_cov_apply
  exact h_cov_apply

lemma G_eq_G_neg (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) (α : Fin n → ι) (A B : SL2C) :
    ∑ β : Fin n → ι, (∏ i, R.σ (-A, -B) (α i) (β i)) * E.H n β z =
    ∑ β : Fin n → ι, (∏ i, R.σ (A, B) (α i) (β i)) * E.H n β z := by
  have h_neg : ((-A, -B) : SL2C × SL2C) = (A, B) * (-1, -1) := by
    ext1
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  have h_sigma : R.σ (-A, -B) = R.σ (A, B) * R.σ (-1, -1) := by
    rw [h_neg, map_mul]
  have h_prod : ∀ β : Fin n → ι, ∏ i, R.σ (-A, -B) (α i) (β i) =
      ∏ i, ∑ k_i : ι, R.σ (A, B) (α i) k_i * R.σ (-1, -1) k_i (β i) := by
    intro β
    apply Finset.prod_congr rfl
    intro i _
    exact congr_fun (congr_fun h_sigma (α i)) (β i)
  have h_sum_prod : ∀ β : Fin n → ι,
      (∏ i, ∑ k_i : ι, R.σ (A, B) (α i) k_i * R.σ (-1, -1) k_i (β i)) =
      ∑ k : Fin n → ι, ∏ i, (R.σ (A, B) (α i) (k i) * R.σ (-1, -1) (k i) (β i)) := by
    intro β
    exact Finset.prod_univ_sum (fun _ => (Finset.univ : Finset ι))
      (fun i k_i => R.σ (A, B) (α i) k_i * R.σ (-1, -1) k_i (β i))
  calc
    ∑ β, (∏ i, R.σ (-A, -B) (α i) (β i)) * E.H n β z
      = ∑ β, (∑ k : Fin n → ι,
          ∏ i, R.σ (A, B) (α i) (k i) * R.σ (-1, -1) (k i) (β i)) * E.H n β z := by
        apply Finset.sum_congr rfl
        intro β _
        rw [h_prod β, h_sum_prod β]
    _ = ∑ β, ∑ k : Fin n → ι,
        (∏ i, R.σ (A, B) (α i) (k i) * R.σ (-1, -1) (k i) (β i)) * E.H n β z := by
        apply Finset.sum_congr rfl
        intro β _
        exact Finset.sum_mul _ _ _
    _ = ∑ k : Fin n → ι, ∑ β,
        (∏ i, R.σ (A, B) (α i) (k i) * R.σ (-1, -1) (k i) (β i)) * E.H n β z := by
        exact Finset.sum_comm
    _ = ∑ k : Fin n → ι, ∑ β,
        (∏ i, R.σ (A, B) (α i) (k i)) * (∏ i, R.σ (-1, -1) (k i) (β i)) * E.H n β z := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro β _
        rw [Finset.prod_mul_distrib]
    _ = ∑ k : Fin n → ι,
        (∏ i, R.σ (A, B) (α i) (k i)) * ∑ β, (∏ i, R.σ (-1, -1) (k i) (β i)) * E.H n β z := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro β _
        ring
    _ = ∑ k : Fin n → ι, (∏ i, R.σ (A, B) (α i) (k i)) * E.H n k z := by
        apply Finset.sum_congr rfl
        intro k _
        have h_S := sum_prod_S_eq_H R W E h_cov n z hz k
        rw [← h_S]

lemma spinor_action_eq_self_imp (A B : SL2C) (h : spinorPhi (A, B) = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    A.1 * X * B.1ᵀ = X := by
  have h_mat : spinorPhi_matrix A B = 1 := by
    have h1 : spinorPhi_matrix A B = (spinorPhi (A, B)).val.val := rfl
    rw [h1, h]
    rfl
  have h_act : ∀ x, spinor_action A.1 B.1 x = x := by
    intro x
    rw [← spinorPhi_matrix_mulVec, h_mat, Matrix.one_mulVec]
  have h1 := h_act (spinor_to_vec X)
  rw [spinor_action, vec_to_spinor_right_inv] at h1
  have h2 := congrArg vec_to_spinor h1
  rw [vec_to_spinor_right_inv, vec_to_spinor_right_inv] at h2
  exact h2

lemma spinorPhi_eq_one_imp (A B : SL2C) (h : spinorPhi (A, B) = 1) :
    (A, B) = (1, 1) ∨ (A, B) = (-1, -1) := by
  have hX := spinor_action_eq_self_imp A B h
  have hAB : A.1 * B.1ᵀ = 1 := by simpa using hX 1
  have hBA : B.1ᵀ * A.1 = 1 := mul_eq_one_comm.mp hAB
  have hcomm : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, A.1 * X = X * A.1 := by
    intro X
    have := hX X
    calc A.1 * X = (A.1 * X * B.1ᵀ) * A.1 := by
          rw [mul_assoc (A.1 * X), hBA, mul_one]
      _ = X * A.1 := by rw [this]
  have e1 := hcomm !![1, 0; 0, 0]
  have e2 := hcomm !![0, 1; 0, 0]
  have hA := Matrix.eta_fin_two A.1
  have hdet : A.1.det = 1 := A.2
  rw [Matrix.det_fin_two] at hdet
  have hb : A.1 0 1 = 0 := by
    have h := (congrFun (congrFun e1 0) 1).symm
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hc : A.1 1 0 = 0 := by
    have h := congrFun (congrFun e1 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have had : A.1 0 0 = A.1 1 1 := by
    have h := congrFun (congrFun e2 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  set a := A.1 0 0 with ha
  have haa : a * a = 1 := by
    rw [hb, hc, ← had] at hdet
    simpa using hdet
  have hA' : A.1 = !![a, 0; 0, a] := by
    rw [Matrix.eta_fin_two A.1, hb, hc, ← had]
  have h_aB00 : a * B.1 0 0 = 1 := by
    have h := congrFun (congrFun hAB 0) 0
    rw [hA'] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hB00 : B.1 0 0 = a := by
    calc B.1 0 0 = (a * a) * B.1 0 0 := by rw [haa, one_mul]
      _ = a * (a * B.1 0 0) := by ring
      _ = a := by rw [h_aB00, mul_one]
  have h_aB11 : a * B.1 1 1 = 1 := by
    have h := congrFun (congrFun hAB 1) 1
    rw [hA'] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hB11 : B.1 1 1 = a := by
    calc B.1 1 1 = (a * a) * B.1 1 1 := by rw [haa, one_mul]
      _ = a * (a * B.1 1 1) := by ring
      _ = a := by rw [h_aB11, mul_one]
  have h_aB01 : a = 0 ∨ B.1 0 1 = 0 := by
    have h := congrFun (congrFun hAB 1) 0
    rw [hA'] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hB01 : B.1 0 1 = 0 := by
    rcases h_aB01 with h0 | h0
    · have ha_ne : a ≠ 0 := by intro h0'; rw [h0'] at haa; simp at haa
      exact absurd h0 ha_ne
    · exact h0
  have h_aB10 : a = 0 ∨ B.1 1 0 = 0 := by
    have h := congrFun (congrFun hAB 0) 1
    rw [hA'] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hB10 : B.1 1 0 = 0 := by
    rcases h_aB10 with h0 | h0
    · have ha_ne : a ≠ 0 := by intro h0'; rw [h0'] at haa; simp at haa
      exact absurd h0 ha_ne
    · exact h0
  have hB' : B.1 = !![a, 0; 0, a] := by
    rw [Matrix.eta_fin_two B.1, hB00, hB01, hB10, hB11]
  rcases mul_self_eq_one_iff.mp haa with h1 | h1
  · left
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [hA', h1]; ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [hB', h1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · right
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [hA', h1]; ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [hB', h1]; ext i j; fin_cases i <;> fin_cases j <;> simp

noncomputable def Tm (R : HolomorphicLorentzRep ι) (n : ℕ) (g : SL2C × SL2C)
    (α β : Fin n → ι) : ℂ :=
  ∏ i, R.σ g (α i) (β i)

lemma Tm_mul (R : HolomorphicLorentzRep ι) (n : ℕ) (g h : SL2C × SL2C) (α β : Fin n → ι) :
    Tm R n (g * h) α β = ∑ γ : Fin n → ι, Tm R n g α γ * Tm R n h γ β := by
  unfold Tm
  have h1 : ∀ i, R.σ (g * h) (α i) (β i) = ∑ k : ι, R.σ g (α i) k * R.σ h k (β i) := by
    intro i; rw [map_mul, Matrix.mul_apply]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset ι))
    (fun i k_i => R.σ g (α i) k_i * R.σ h k_i (β i))
  have h3 : ∏ i, ∑ k_i : ι, R.σ g (α i) k_i * R.σ h k_i (β i)
      = ∑ k : Fin n → ι, ∏ i, (R.σ g (α i) (k i) * R.σ h (k i) (β i)) := h2
  rw [h3]
  apply Finset.sum_congr rfl
  intro γ _
  exact Finset.prod_mul_distrib

lemma Tm_one (R : HolomorphicLorentzRep ι) (n : ℕ) (α β : Fin n → ι) :
    Tm R n 1 α β = if α = β then 1 else 0 := by
  unfold Tm
  rw [map_one]
  by_cases h : α = β
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma Tm_injective (R : HolomorphicLorentzRep ι) (n : ℕ) (g : SL2C × SL2C)
    (v : (Fin n → ι) → ℂ) (h : ∀ α, ∑ β, Tm R n g α β * v β = 0) : ∀ γ, v γ = 0 := by
  intro γ
  have h1 : ∑ α, Tm R n g⁻¹ γ α * (∑ β, Tm R n g α β * v β) = 0 := by
    simp [h]
  have h2 : ∑ α, Tm R n g⁻¹ γ α * (∑ β, Tm R n g α β * v β) = v γ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have key : ∀ β, ∑ α, Tm R n g⁻¹ γ α * (Tm R n g α β * v β) =
        (if γ = β then 1 else 0) * v β := by
      intro β
      rw [← Tm_one R n γ β, ← inv_mul_cancel g, Tm_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun α _ => by ring)
    simp_rw [key]
    simp
  rw [← h2]; exact h1

noncomputable def dd (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (n : ℕ) (z : Fin n → Fin 4 → ℂ) (g : SL2C × SL2C) (α : Fin n → ι) : ℂ :=
  E.H n α (spinorPhi g • z) - ∑ β, Tm R n g α β * E.H n β z

lemma dd_mul (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (n : ℕ) (z : Fin n → Fin 4 → ℂ) (h g : SL2C × SL2C) (α : Fin n → ι) :
    dd R W E n z (h * g) α =
      (E.H n α (spinorPhi h • (spinorPhi g • z)) -
        ∑ β, Tm R n h α β * E.H n β (spinorPhi g • z)) +
      ∑ β, Tm R n h α β * dd R W E n z g β := by
  unfold dd
  have e1 : spinorPhi (h * g) • z = spinorPhi h • (spinorPhi g • z) := by
    rw [map_mul]; exact mul_smul _ _ _
  rw [e1]
  have e2 : ∑ γ, Tm R n (h * g) α γ * E.H n γ z =
      ∑ β, Tm R n h α β * ∑ γ, Tm R n g β γ * E.H n γ z := by
    simp_rw [Tm_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; ring
  rw [e2]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

lemma dd_neg (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (g : SL2C × SL2C) (α : Fin n → ι) :
    dd R W E n z (-g.1, -g.2) α = dd R W E n z g α := by
  obtain ⟨A, B⟩ := g
  unfold dd Tm
  rw [Geometry.PolarDecomposition.spinorPhi_neg_neg A B]
  have := G_eq_G_neg R W E h_cov n z hz α A B
  rw [this]

lemma dd_eq_of_phi_eq (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (g g' : SL2C × SL2C) (h : spinorPhi g = spinorPhi g') (α : Fin n → ι) :
    dd R W E n z g' α = dd R W E n z g α := by
  have hk : spinorPhi (g⁻¹ * g') = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hg' : g' = g * (g⁻¹ * g') := by simp
  rcases spinorPhi_eq_one_imp (g⁻¹ * g').1 (g⁻¹ * g').2 hk with h1 | h1
  · have : g⁻¹ * g' = 1 := h1
    rw [this, mul_one] at hg'
    rw [← hg']
  · have h2 : g⁻¹ * g' = (-1, -1) := h1
    rw [h2] at hg'
    have h3 : g' = (-g.1, -g.2) := by
      rw [hg']
      refine Prod.ext ?_ ?_ <;> simp
    rw [h3]
    exact dd_neg R W E h_cov n z hz g α

noncomputable def gcart (x : Fin 6 → ℂ) : SL2C × SL2C :=
  (sl2c_chart_invFun (local_chart_e x).1, sl2c_chart_invFun (local_chart_e x).2)

lemma local_chart_eq (x : Fin 6 → ℂ) : local_chart x = spinorPhi (gcart x) := rfl

lemma local_nbhd (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ) (g1 : SL2C × SL2C)
    (hg1 : spinorPhi g1 • z ∈ forward_tube_n n) :
    ∀ᶠ Λ in 𝓝 (spinorPhi g1), ∃ x : Fin 6 → ℂ, Λ = spinorPhi (gcart x * g1) ∧
      ∀ α, vector_bhw_diff R W E n (spinorPhi g1 • z) α x = 0 := by
  have h_ev : ∀ᶠ x in 𝓝 (0 : Fin 6 → ℂ), ∀ α : Fin n → ι,
      vector_bhw_diff R W E n (spinorPhi g1 • z) α x = 0 :=
    Filter.eventually_all.mpr (fun α => vector_bhw_diff_eq_zero_near_zero R W E h_cov n _ hg1 α)
  obtain ⟨U, hU, hUeq⟩ := eventually_iff_exists_mem.mp h_ev
  have h_img := local_chart_isOpenMap_at_zero U hU
  have h_mult : Tendsto (fun Λ : SpecialSpecialComplexLorentzGroup => Λ * (spinorPhi g1)⁻¹)
      (𝓝 (spinorPhi g1)) (𝓝 1) := by
    have h0 := (continuous_mul_const (spinorPhi g1)⁻¹ : Continuous
      (fun Λ : SpecialSpecialComplexLorentzGroup => Λ * (spinorPhi g1)⁻¹)).tendsto (spinorPhi g1)
    rwa [mul_inv_cancel] at h0
  filter_upwards [h_mult h_img] with Λ hΛ
  obtain ⟨x, hx, hxe⟩ := hΛ
  refine ⟨x, ?_, hUeq x hx⟩
  rw [map_mul, ← local_chart_eq, hxe, inv_mul_cancel_right]

theorem complex_covariance_of_real (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) :
    ComplexCovariant R E := by
  intro n A B z hz_tube hz_trans α
  let D := orbit_domain n z
  have hD_conn : IsConnected D := is_connected_orbit_domain n z hz_tube
  have hD_open : IsOpen D := orbit_domain_isOpen n z
  let u : Set SpecialSpecialComplexLorentzGroup :=
    {Λ | Λ ∈ D ∧ ∃ g, spinorPhi g = Λ ∧ ∀ α, dd R W E n z g α = 0}
  let v : Set SpecialSpecialComplexLorentzGroup := D \ u
  have hu_open : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro Λ0 ⟨hΛ0D, g0, hg0, hd0⟩
    subst hg0
    have hz0 : spinorPhi g0 • z ∈ forward_tube_n n := hΛ0D
    have h_loc := local_nbhd R W E h_cov n z g0 hz0
    have h_D : D ∈ 𝓝 (spinorPhi g0) := hD_open.mem_nhds hΛ0D
    filter_upwards [h_loc, h_D] with Λ ⟨x, hΛx, hx0⟩ hD
    refine ⟨hD, gcart x * g0, hΛx.symm, ?_⟩
    intro α'
    rw [dd_mul]
    have h1 : E.H n α' (spinorPhi (gcart x) • (spinorPhi g0 • z)) -
        ∑ β, Tm R n (gcart x) α' β * E.H n β (spinorPhi g0 • z) =
        vector_bhw_diff R W E n (spinorPhi g0 • z) α' x := rfl
    rw [h1, hx0 α']
    simp [hd0]
  have hv_open : IsOpen v := by
    rw [isOpen_iff_mem_nhds]
    rintro Λ1 ⟨hΛ1D, hΛ1u⟩
    obtain ⟨g1, hg1⟩ := spinorPhi_surjective Λ1
    subst hg1
    have hz1 : spinorPhi g1 • z ∈ forward_tube_n n := hΛ1D
    have h_loc := local_nbhd R W E h_cov n z g1 hz1
    have h_D : D ∈ 𝓝 (spinorPhi g1) := hD_open.mem_nhds hΛ1D
    filter_upwards [h_loc, h_D] with Λ ⟨x, hΛx, hx0⟩ hD
    refine ⟨hD, ?_⟩
    rintro ⟨_, g', hg', hd'⟩
    apply hΛ1u
    refine ⟨hΛ1D, g1, rfl, ?_⟩
    have hphi : spinorPhi (gcart x * g1) = spinorPhi g' := by rw [← hΛx, hg']
    have hzero : ∀ α', dd R W E n z (gcart x * g1) α' = 0 := by
      intro α'
      rw [dd_eq_of_phi_eq R W E h_cov n z hz_tube _ _ hphi.symm α']
      exact hd' α'
    have hzero' : ∀ α', ∑ β, Tm R n (gcart x) α' β * dd R W E n z g1 β = 0 := by
      intro α'
      have := hzero α'
      rw [dd_mul] at this
      have h1 : E.H n α' (spinorPhi (gcart x) • (spinorPhi g1 • z)) -
          ∑ β, Tm R n (gcart x) α' β * E.H n β (spinorPhi g1 • z) =
          vector_bhw_diff R W E n (spinorPhi g1 • z) α' x := rfl
      rw [h1, hx0 α', zero_add] at this
      exact this
    exact Tm_injective R n (gcart x) _ hzero'
  have huv : Disjoint u v := by
    rw [Set.disjoint_iff]
    rintro Λ ⟨hu, hv⟩
    exact hv.2 hu
  have h_union : D ⊆ u ∪ v := by
    intro Λ hΛ
    by_cases h : Λ ∈ u
    · exact Or.inl h
    · exact Or.inr ⟨hΛ, h⟩
  have h_nonempty : (D ∩ u).Nonempty := by
    have h1 : (1 : SpecialSpecialComplexLorentzGroup) ∈ D := by
      change (1 : SpecialSpecialComplexLorentzGroup) • z ∈ forward_tube_n n
      have e : (1 : SpecialSpecialComplexLorentzGroup) • z = z := one_smul _ z
      rw [e]; exact hz_tube
    refine ⟨1, h1, h1, 1, map_one _, ?_⟩
    intro α'
    unfold dd
    have e : (1 : SpecialSpecialComplexLorentzGroup) • z = z := one_smul _ z
    rw [map_one, e]
    simp [Tm_one]
  have h_sub : D ⊆ u :=
    hD_conn.isPreconnected.subset_left_of_subset_union hu_open hv_open huv h_union h_nonempty
  have hmem : spinorPhi (A, B) ∈ u := h_sub hz_trans
  obtain ⟨_, g, hg, hd⟩ := hmem
  have := dd_eq_of_phi_eq R W E h_cov n z hz_tube g (A, B) hg α
  rw [hd α] at this
  unfold dd Tm at this
  exact sub_eq_zero.mp this

noncomputable def spinorPT : SpecialSpecialComplexLorentzGroup :=
  spinorPhi (-1, 1)

lemma spinorPT_val_unit :
    spinorPT.val = -(1 : Matrix.GeneralLinearGroup (Fin 4) ℂ) := by
  dsimp [spinorPT]
  have h := Geometry.PolarDecomposition.spinorPhi_neg_left (1 : SL2C) (1 : SL2C)
  have h1 : spinorPhi ((1 : SL2C), (1 : SL2C)) = 1 := map_one spinorPhi
  rw [h1] at h
  exact h

lemma spinorPT_val :
    spinorPT.val.val = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := congrArg Units.val spinorPT_val_unit
  exact h

lemma spinorPhi_one_neg_one :
    spinorPhi ((1 : SL2C), (-1 : SL2C)) = spinorPT := by
  dsimp [spinorPT]
  have h := Geometry.PolarDecomposition.spinorPhi_neg_neg (-1 : SL2C) (1 : SL2C)
  rw [neg_neg] at h
  exact h

lemma spinorPT_smul_vec (v : Fin 4 → ℂ) :
    spinorPT • v = -v := by
  change (spinorPT.val.val).mulVec v = -v
  rw [spinorPT_val, Matrix.neg_mulVec, Matrix.one_mulVec]

lemma spinorPT_smul (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    spinorPT • z = -z := by
  ext i k
  exact congrFun (spinorPT_smul_vec (z i)) k

lemma spinorPhi_neg_one_one_smul (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    spinorPhi ((-1 : SL2C), (1 : SL2C)) • z = -z :=
  spinorPT_smul n z

lemma spinorPhi_one_neg_one_smul (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    spinorPhi ((1 : SL2C), (-1 : SL2C)) • z = -z := by
  rw [spinorPhi_one_neg_one]
  exact spinorPT_smul n z

lemma spinorPT_mul_self :
    spinorPT * spinorPT = 1 := by
  dsimp [spinorPT]
  rw [← map_mul]
  have h : ((-1 : SL2C), (1 : SL2C)) * ((-1 : SL2C), (1 : SL2C)) = 1 := by
    ext1 <;> simp
  rw [h, map_one]

lemma spinorPT_inv :
    spinorPT⁻¹ = spinorPT :=
  inv_eq_of_mul_eq_one_right spinorPT_mul_self

lemma neg_mem_forward_light_cone_iff (v : Fin 4 → ℝ) :
    -v ∈ forward_light_cone ↔ v ∈ backward_light_cone := by
  dsimp [forward_light_cone, backward_light_cone]
  rw [minkowskiInner_explicit, minkowskiInner_explicit]
  simp only [Pi.neg_apply, neg_mul_neg]
  constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨by linarith, h1⟩

lemma neg_mem_backward_light_cone_iff (v : Fin 4 → ℝ) :
    -v ∈ backward_light_cone ↔ v ∈ forward_light_cone := by
  rw [← neg_mem_forward_light_cone_iff, neg_neg]

lemma neg_diff_im_eq (n : ℕ) (z : Fin n → Fin 4 → ℂ) (i : Fin n) (hi : i.val + 1 < n) :
    (fun k => -(((-z) i - (-z) ⟨i.val + 1, hi⟩) k).im) =
      -(fun k => -((z i - z ⟨i.val + 1, hi⟩) k).im) := by
  ext k
  simp only [Pi.neg_apply, Pi.sub_apply, Complex.sub_im, Complex.neg_im]
  ring

lemma neg_mem_forward_tube_n_iff (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    -z ∈ forward_tube_n n ↔ z ∈ backward_tube_n n := by
  constructor
  · intro hz i hi
    have h := hz i hi
    rw [neg_diff_im_eq, neg_mem_forward_light_cone_iff] at h
    exact h
  · intro hz i hi
    have h := hz i hi
    rw [← neg_mem_forward_light_cone_iff, ← neg_diff_im_eq] at h
    exact h

lemma neg_rev_diff_eq (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (i : Fin n) (hi : i.val + 1 < n) :
    ((-(z ∘ Fin.rev)) i - (-(z ∘ Fin.rev)) ⟨i.val + 1, hi⟩) =
      z ⟨n - 1 - (i.val + 1), by omega⟩ -
      z ⟨(n - 1 - (i.val + 1)) + 1, by omega⟩ := by
  ext k
  simp only [Pi.neg_apply, Pi.sub_apply, Function.comp_apply]
  have h1 : (Fin.rev ⟨i.val + 1, hi⟩ : Fin n) = ⟨n - 1 - (i.val + 1), by omega⟩ := by
    ext
    dsimp [Fin.rev]
    omega
  have h2 : (Fin.rev i : Fin n) = ⟨(n - 1 - (i.val + 1)) + 1, by omega⟩ := by
    ext
    dsimp [Fin.rev]
    omega
  rw [h1, h2]
  ring

lemma neg_rev_mem_forward_tube_n (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) :
    -(z ∘ Fin.rev) ∈ forward_tube_n n := by
  intro i hi
  rw [neg_rev_diff_eq n z i hi]
  exact hz ⟨n - 1 - (i.val + 1), by omega⟩ (by dsimp; omega)

lemma neg_rev_involutive (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    -((-(z ∘ Fin.rev)) ∘ Fin.rev) = z := by
  ext i k
  simp [Fin.rev_rev]

lemma neg_rev_mem_forward_tube_n_iff (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    -(z ∘ Fin.rev) ∈ forward_tube_n n ↔ z ∈ forward_tube_n n := by
  constructor
  · intro h
    have h2 := neg_rev_mem_forward_tube_n n (-(z ∘ Fin.rev)) h
    rwa [neg_rev_involutive] at h2
  · exact neg_rev_mem_forward_tube_n n z

lemma rev_mem_backward_tube_n (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) :
    (z ∘ Fin.rev) ∈ backward_tube_n n :=
  (neg_mem_forward_tube_n_iff n (z ∘ Fin.rev)).mp (neg_rev_mem_forward_tube_n n z hz)

lemma spinorPT_smul_rev_mem_forward_tube_n (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) :
    spinorPT • (z ∘ Fin.rev) ∈ forward_tube_n n := by
  rw [spinorPT_smul]
  exact neg_rev_mem_forward_tube_n n z hz

lemma backward_tube_subset_extended_tube_n (n : ℕ) :
    backward_tube_n n ⊆ extended_tube_n n := by
  intro z hz
  have h_neg : -z ∈ forward_tube_n n := (neg_mem_forward_tube_n_iff n z).mpr hz
  dsimp [extended_tube_n]
  rw [Set.mem_iUnion]
  refine ⟨spinorPT, -z, h_neg, ?_⟩
  dsimp
  rw [spinorPT_smul, neg_neg]

lemma rev_mem_extended_tube_n (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (hz : z ∈ forward_tube_n n) :
    (z ∘ Fin.rev) ∈ extended_tube_n n :=
  backward_tube_subset_extended_tube_n n (rev_mem_backward_tube_n n z hz)

theorem vladimirov_complexCovariant (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) :
    ComplexCovariant R (vladimirovTubeExtension R W hspec hP) :=
  complex_covariance_of_real R W
    (vladimirovTubeExtension R W hspec hP)
    (vladimirov_tubeCovariant R W hspec hP)

lemma prod_spinParity (R : HolomorphicLorentzRep ι) (ε : ℂ)
    (hε : R.HasSpinParity ε) (n : ℕ) (α β : Fin n → ι) :
    (∏ i : Fin n, R.σ (-1, -1) (α i) (β i)) = if α = β then ε ^ n else 0 := by
  rw [hε.1]
  by_cases h : α = β
  · subst h
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [Matrix.one_apply_ne hi])

theorem tube_spin_parity_selection (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (ε : ℂ) (hε : R.HasSpinParity ε)
    (n : ℕ) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) (α : Fin n → ι) :
    E.H n α z = ε ^ n * E.H n α z := by
  have h_sum := sum_prod_S_eq_H R W E h_cov n z hz α
  simp_rw [prod_spinParity R ε hε n α] at h_sum
  simpa using h_sum

theorem tube_eq_zero_of_odd_fermion (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hε : R.HasSpinParity (-1))
    (n : ℕ) (hn : Odd n) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) (α : Fin n → ι) :
    E.H n α z = 0 := by
  have h_sel := tube_spin_parity_selection R W E h_cov (-1) hε n z hz α
  rw [Odd.neg_one_pow hn] at h_sel
  linear_combination (1 / 2 : ℂ) * h_sel

open MeasureTheory

noncomputable def tubeBasePoint (n : ℕ) : Fin n → Fin 4 → ℂ :=
  fun i k => Complex.I * (((i.val : ℝ) * unit_time_vector k : ℝ) : ℂ)

lemma tubeBasePoint_mem_forward_tube_n (n : ℕ) :
    tubeBasePoint n ∈ forward_tube_n n := by
  intro i hi
  have h_eq : (fun k => -((tubeBasePoint n i - tubeBasePoint n ⟨i.val + 1, hi⟩) k).im) =
      unit_time_vector := by
    ext k
    simp only [tubeBasePoint, Pi.sub_apply, Complex.sub_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [h_eq]
  exact unit_time_vector_mem_forward_light_cone

def spacelikeVec : Fin 4 → ℝ :=
  fun k => if k = 1 then -1 else 0

lemma is_spacelike_of_mem_ball_spacelikeVec (u : Fin 4 → ℝ)
    (hu : u ∈ Metric.ball spacelikeVec (1 / 2)) :
    is_spacelike u := by
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have h0 : ‖(u - spacelikeVec) 0‖ < 1 / 2 :=
    lt_of_le_of_lt (norm_le_pi_norm (u - spacelikeVec) 0) hu
  have h1 : ‖(u - spacelikeVec) 1‖ < 1 / 2 :=
    lt_of_le_of_lt (norm_le_pi_norm (u - spacelikeVec) 1) hu
  have h0_eq : (u - spacelikeVec) 0 = u 0 := by
    dsimp [spacelikeVec]; ring
  have h1_eq : (u - spacelikeVec) 1 = u 1 + 1 := by
    dsimp [spacelikeVec]; ring
  rw [h0_eq, Real.norm_eq_abs, abs_lt] at h0
  rw [h1_eq, Real.norm_eq_abs, abs_lt] at h1
  have h2_sq : 0 ≤ u 2 * u 2 := mul_self_nonneg (u 2)
  have h3_sq : 0 ≤ u 3 * u 3 := mul_self_nonneg (u 3)
  dsimp [is_spacelike]
  rw [minkowskiInner_explicit]
  nlinarith

def jostCenter (n : ℕ) : Fin n → Fin 4 → ℝ :=
  fun i k => if k = 1 then (i.val : ℝ) else 0

lemma jostCenter_diff (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) :
    jostCenter n i - jostCenter n ⟨i.val + 1, hi⟩ = spacelikeVec := by
  ext k
  dsimp [jostCenter, spacelikeVec]
  split_ifs <;> push_cast <;> ring

lemma ball_jostCenter_subset_jost_points_n (n : ℕ) :
    Metric.ball (jostCenter n) (1 / 4) ⊆ jost_points_n n := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h_diff : jost_differences_n n x ⊆ Metric.ball spacelikeVec (1 / 2) := by
    rintro v ⟨i, hi, rfl⟩
    let j : Fin n := ⟨i.val + 1, hi⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h_sub : x i - x j - spacelikeVec =
        (x - jostCenter n) i - (x - jostCenter n) j := by
      rw [← jostCenter_diff n i hi]
      ext k
      simp only [Pi.sub_apply]
      ring
    rw [h_sub]
    have hi_norm : ‖(x - jostCenter n) i‖ ≤ ‖x - jostCenter n‖ :=
      norm_le_pi_norm (x - jostCenter n) i
    have hj_norm : ‖(x - jostCenter n) j‖ ≤ ‖x - jostCenter n‖ :=
      norm_le_pi_norm (x - jostCenter n) j
    have h_tri : ‖(x - jostCenter n) i - (x - jostCenter n) j‖ ≤
        ‖(x - jostCenter n) i‖ + ‖(x - jostCenter n) j‖ :=
      norm_sub_le _ _
    linarith
  have h_hull : jost_convex_hull n x ⊆ Metric.ball spacelikeVec (1 / 2) :=
    convexHull_min h_diff (convex_ball spacelikeVec (1 / 2))
  intro v hv
  exact is_spacelike_of_mem_ball_spacelikeVec v (h_hull hv)

noncomputable def jostBump (n : ℕ) : ContDiffBump (jostCenter n) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma jostBump_complex_hasCompactSupport (n : ℕ) :
    HasCompactSupport (fun x : Fin n → Fin 4 → ℝ => ((jostBump n x : ℝ) : ℂ)) :=
  (jostBump n).hasCompactSupport.comp_left Complex.ofReal_zero

lemma jostBump_complex_contDiff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → Fin 4 → ℝ => ((jostBump n x : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (jostBump n).contDiff

noncomputable def jostSchwartz (n : ℕ) : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (jostBump_complex_hasCompactSupport n).toSchwartzMap (jostBump_complex_contDiff n)

lemma jostSchwartz_apply (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    jostSchwartz n x = ((jostBump n x : ℝ) : ℂ) := rfl

lemma jostSchwartz_tsupport_subset_jost_points (n : ℕ) :
    tsupport (jostSchwartz n : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ jost_points_n n := by
  have h_supp : Function.support (jostSchwartz n : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
      Metric.ball (jostCenter n) (1 / 8) := by
    intro x hx
    have hx_bump : jostBump n x ≠ 0 := by
      intro h0
      apply hx
      rw [jostSchwartz_apply, h0, Complex.ofReal_zero]
    have hx_s : x ∈ Function.support (jostBump n) := hx_bump
    rw [(jostBump n).support_eq] at hx_s
    exact hx_s
  have h_tsupp : tsupport (jostSchwartz n : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
      Metric.closedBall (jostCenter n) (1 / 8) :=
    (closure_mono h_supp).trans Metric.closure_ball_subset_closedBall
  refine h_tsupp.trans (fun x hx => ball_jostCenter_subset_jost_points_n n ?_)
  exact Metric.closedBall_subset_ball (by norm_num) hx

lemma jostSchwartz_mem_jost_points_of_ne_zero (n : ℕ) (x : Fin n → Fin 4 → ℝ)
    (hx : jostSchwartz n x ≠ 0) :
    x ∈ jost_points_n n :=
  jostSchwartz_tsupport_subset_jost_points n (subset_tsupport _ hx)

lemma integral_jostSchwartz_ne_zero (n : ℕ) :
    (∫ x : Fin n → Fin 4 → ℝ, jostSchwartz n x) ≠ 0 := by
  have h_re : (∫ x : Fin n → Fin 4 → ℝ, ((jostBump n x : ℝ) : ℂ)) =
      Complex.ofReal (∫ x : Fin n → Fin 4 → ℝ, (jostBump n x : ℝ)) :=
    integral_ofReal
  intro h0
  change (∫ x : Fin n → Fin 4 → ℝ, ((jostBump n x : ℝ) : ℂ)) = 0 at h0
  rw [h_re, Complex.ofReal_eq_zero] at h0
  exact ne_of_gt (ContDiffBump.integral_pos (jostBump n)) h0

lemma abs_det_of_involutive_cle (n : ℕ)
    (e : (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin n → Fin 4 → ℝ))
    (h_inv : ∀ x, e (e x) = x) :
    |LinearMap.det e.toLinearMap| = 1 := by
  have h_comp : e.toLinearMap.comp e.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact h_inv x
  have h_det := congr_arg LinearMap.det h_comp
  rw [LinearMap.det_comp, LinearMap.det_id] at h_det
  rcases mul_self_eq_one_iff.mp h_det with h | h
  · rw [h, abs_one]
  · rw [h, abs_neg, abs_one]

lemma measurePreserving_of_involutive_cle (n : ℕ)
    (e : (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin n → Fin 4 → ℝ))
    (h_inv : ∀ x, e (e x) = x) :
    MeasurePreserving e volume volume := by
  have h_abs := abs_det_of_involutive_cle n e h_inv
  have h_det_ne : LinearMap.det e.toLinearMap ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at h_abs
    exact zero_ne_one h_abs
  have h_map := Measure.map_linearMap_addHaar_eq_smul_addHaar volume h_det_ne
  rw [abs_inv, h_abs, inv_one, ENNReal.ofReal_one, one_smul] at h_map
  exact ⟨e.continuous.measurable, h_map⟩

lemma integral_comp_of_involutive_cle (n : ℕ)
    (e : (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin n → Fin 4 → ℝ))
    (h_inv : ∀ x, e (e x) = x)
    (g : (Fin n → Fin 4 → ℝ) → ℂ) :
    (∫ x, g (e x)) = ∫ x, g x := by
  have h_meas := measurePreserving_of_involutive_cle n e h_inv
  have h_emb : MeasurableEmbedding e := e.toHomeomorph.isClosedEmbedding.measurableEmbedding
  exact h_meas.integral_comp h_emb g

def revLinearEquiv (n : ℕ) : (Fin n → Fin 4 → ℝ) ≃ₗ[ℝ] (Fin n → Fin 4 → ℝ) where
  toFun x i := x (Fin.rev i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x i := x (Fin.rev i)
  left_inv x := by ext i k; simp [Fin.rev_rev]
  right_inv x := by ext i k; simp [Fin.rev_rev]

noncomputable def revCLE (n : ℕ) : (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin n → Fin 4 → ℝ) :=
  (revLinearEquiv n).toContinuousLinearEquiv

lemma revCLE_apply (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    revCLE n x = fun i => x (Fin.rev i) := rfl

lemma revCLE_involutive (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    revCLE n (revCLE n x) = x := by
  ext i k
  simp [revCLE_apply, Fin.rev_rev]

lemma integral_comp_rev (n : ℕ) (g : (Fin n → Fin 4 → ℝ) → ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, g (fun i => x (Fin.rev i))) = ∫ x, g x :=
  integral_comp_of_involutive_cle n (revCLE n) (revCLE_involutive n) g

noncomputable def schwartzRevCLM (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (revCLE n)

@[simp]
lemma schwartzRevCLM_apply (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) :
    schwartzRevCLM n f x = f (fun i => x (Fin.rev i)) := rfl

def pctLinearEquiv (n : ℕ) : (Fin n → Fin 4 → ℝ) ≃ₗ[ℝ] (Fin n → Fin 4 → ℝ) where
  toFun x i := -x (Fin.rev i)
  map_add' x y := by ext i k; simp [add_comm]
  map_smul' c x := by ext i k; simp
  invFun x i := -x (Fin.rev i)
  left_inv x := by ext i k; simp [Fin.rev_rev]
  right_inv x := by ext i k; simp [Fin.rev_rev]

noncomputable def pctCLE (n : ℕ) : (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin n → Fin 4 → ℝ) :=
  (pctLinearEquiv n).toContinuousLinearEquiv

lemma pctCLE_apply (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    pctCLE n x = fun i => -x (Fin.rev i) := rfl

lemma pctCLE_involutive (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    pctCLE n (pctCLE n x) = x := by
  ext i k
  simp [pctCLE_apply, Fin.rev_rev]

lemma integral_comp_pct (n : ℕ) (g : (Fin n → Fin 4 → ℝ) → ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, g (fun i => -x (Fin.rev i))) = ∫ x, g x :=
  integral_comp_of_involutive_cle n (pctCLE n) (pctCLE_involutive n) g

noncomputable def schwartzPCTCLM (n : ℕ) :
    SchwartzMap (Fin n → Fin 4 → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (pctCLE n)

@[simp]
lemma schwartzPCTCLM_apply (n : ℕ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) :
    schwartzPCTCLM n f x = f (fun i => -x (Fin.rev i)) := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_eq_zero_eval {W : WightmanFamily ι} (hspec : ZeroMomentumSpectrumCondition W)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    vladimirov_H W n α z = vladimirov_H W n α 0 :=
  vladimirov_H_eq_const_of_zero_fourier W n α (hspec n α) z

omit [Fintype ι] [DecidableEq ι] in
lemma W_n_eq_vladimirov_H_zero_mul_integral {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    W n α f = vladimirov_H W n α 0 * ∫ x, f x :=
  W_n_eq_integral_of_zero_fourier W n α (hspec n α) f

def TubeWeakLocality (η : ℂ) {W : WightmanFamily ι} (E : TubeExtension W) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
    z ∈ forward_tube_n n →
    E.H n α (-(z ∘ Fin.rev)) = η ^ (n * (n - 1) / 2) * E.H n (α ∘ Fin.rev) z

omit [Fintype ι] [DecidableEq ι] in
lemma vladimirov_H_zero_weakLocality {W : WightmanFamily ι} {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hloc : WeakLocality η W)
    (n : ℕ) (α : Fin n → ι) :
    vladimirov_H W n α 0 = η ^ (n * (n - 1) / 2) * vladimirov_H W n (α ∘ Fin.rev) 0 := by
  let f := jostSchwartz n
  let f' := schwartzRevCLM n f
  have hf_jost : tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ jost_points_n n :=
    jostSchwartz_tsupport_subset_jost_points n
  have hf'_rev : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x (Fin.rev i)) = f x := by
    intro x
    dsimp [f']
    congr 1
    ext i k
    simp [Fin.rev_rev]
  have hW := hloc n α f f' hf_jost hf'_rev
  rw [W_n_eq_vladimirov_H_zero_mul_integral hspec n α f,
      W_n_eq_vladimirov_H_zero_mul_integral hspec n (α ∘ Fin.rev) f'] at hW
  have h_int_eq : (∫ x, f' x) = ∫ x, f x :=
    integral_comp_rev n f
  rw [h_int_eq, ← mul_assoc] at hW
  exact mul_right_cancel₀ (integral_jostSchwartz_ne_zero n) hW

theorem vladimirov_tubeWeakLocality (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W) :
    TubeWeakLocality η (vladimirovTubeExtension R W hspec hP) := by
  intro n α z _hz
  change vladimirov_H W n α (-(z ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) * vladimirov_H W n (α ∘ Fin.rev) z
  rw [vladimirov_H_eq_zero_eval hspec n α (-(z ∘ Fin.rev)),
      vladimirov_H_eq_zero_eval hspec n (α ∘ Fin.rev) z]
  exact vladimirov_H_zero_weakLocality hspec hloc n α

theorem global_weakLocality_of_tubeWeakLocality (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (h_tloc : TubeWeakLocality η (vladimirovTubeExtension R W hspec hP))
    (n : ℕ) (α : Fin n → ι) (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x (Fin.rev i)) = f x) :
    W n α f = η ^ (n * (n - 1) / 2) * W n (α ∘ Fin.rev) f' := by
  have h_base := h_tloc n α (tubeBasePoint n) (tubeBasePoint_mem_forward_tube_n n)
  change vladimirov_H W n α (-(tubeBasePoint n ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) * vladimirov_H W n (α ∘ Fin.rev) (tubeBasePoint n) at h_base
  rw [vladimirov_H_eq_zero_eval hspec n α (-(tubeBasePoint n ∘ Fin.rev)),
      vladimirov_H_eq_zero_eval hspec n (α ∘ Fin.rev) (tubeBasePoint n)] at h_base
  rw [W_n_eq_vladimirov_H_zero_mul_integral hspec n α f,
      W_n_eq_vladimirov_H_zero_mul_integral hspec n (α ∘ Fin.rev) f']
  have h_int : (∫ x, f x) = ∫ x, f' x := by
    have h_f_eq : (fun x : Fin n → Fin 4 → ℝ => f x) =
        (fun x => f' (fun i => x (Fin.rev i))) := by
      ext x
      exact (hf' x).symm
    rw [h_f_eq]
    exact integral_comp_rev n f'
  rw [h_base, h_int, mul_assoc]

theorem weakLocality_of_vladimirov_tubeWeakLocality (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (h_tloc : TubeWeakLocality η (vladimirovTubeExtension R W hspec hP)) :
    WeakLocality η W := by
  intro n α f f' _hf_jost hf'
  exact global_weakLocality_of_tubeWeakLocality R W hspec hP h_tloc n α f f' hf'

theorem jost_theorem_vladimirov (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) :
    WeakLocality η W ↔ TubeWeakLocality η (vladimirovTubeExtension R W hspec hP) :=
  ⟨vladimirov_tubeWeakLocality R W hspec hP,
   weakLocality_of_vladimirov_tubeWeakLocality R W hspec hP⟩

theorem global_weakLocality_of_weakLocality (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W)
    (n : ℕ) (α : Fin n → ι) (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x (Fin.rev i)) = f x) :
    W n α f = η ^ (n * (n - 1) / 2) * W n (α ∘ Fin.rev) f' :=
  global_weakLocality_of_tubeWeakLocality R W hspec hP
    (vladimirov_tubeWeakLocality R W hspec hP hloc) n α f f' hf'

lemma forward_tube_zero_mem : (0 : Fin 0 → Fin 4 → ℂ) ∈ forward_tube_n 0 :=
  fun i _ => Fin.elim0 i

lemma mem_orbit_domain_zero (Λ : SpecialSpecialComplexLorentzGroup) :
    Λ ∈ orbit_domain 0 0 :=
  fun i _ => Fin.elim0 i

lemma vector_bhw_diff_eq_of_const (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (n : ℕ)
    (h_const : ∀ (α : Fin n → ι) (w : Fin n → Fin 4 → ℂ), E.H n α w = E.H n α 0)
    (w1 w2 : Fin n → Fin 4 → ℂ) (α : Fin n → ι) (x : Fin 6 → ℂ) :
    vector_bhw_diff R W E n w1 α x = vector_bhw_diff R W E n w2 α x := by
  unfold vector_bhw_diff
  simp_rw [h_const]

lemma local_nbhd_of_const (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (n : ℕ)
    (h_const : ∀ (α : Fin n → ι) (w : Fin n → Fin 4 → ℂ), E.H n α w = E.H n α 0)
    (g1 : SL2C × SL2C) :
    ∀ᶠ Λ in 𝓝 (spinorPhi g1), ∃ x : Fin 6 → ℂ, Λ = spinorPhi (gcart x * g1) ∧
      ∀ α, vector_bhw_diff R W E n (spinorPhi g1 • tubeBasePoint n) α x = 0 := by
  have h_ev0 : ∀ᶠ x in 𝓝 (0 : Fin 6 → ℂ), ∀ α : Fin n → ι,
      vector_bhw_diff R W E n (tubeBasePoint n) α x = 0 :=
    Filter.eventually_all.mpr (fun α =>
      vector_bhw_diff_eq_zero_near_zero R W E h_cov n (tubeBasePoint n)
        (tubeBasePoint_mem_forward_tube_n n) α)
  have h_ev : ∀ᶠ x in 𝓝 (0 : Fin 6 → ℂ), ∀ α : Fin n → ι,
      vector_bhw_diff R W E n (spinorPhi g1 • tubeBasePoint n) α x = 0 := by
    apply Filter.Eventually.mono h_ev0
    intro x hx α
    rw [vector_bhw_diff_eq_of_const R W E n h_const _ (tubeBasePoint n)]
    exact hx α
  obtain ⟨U, hU, hUeq⟩ := eventually_iff_exists_mem.mp h_ev
  have h_img := local_chart_isOpenMap_at_zero U hU
  have h_mult : Tendsto (fun Λ : SpecialSpecialComplexLorentzGroup => Λ * (spinorPhi g1)⁻¹)
      (𝓝 (spinorPhi g1)) (𝓝 1) := by
    have h0 := (continuous_mul_const (spinorPhi g1)⁻¹ : Continuous
      (fun Λ : SpecialSpecialComplexLorentzGroup => Λ * (spinorPhi g1)⁻¹)).tendsto (spinorPhi g1)
    rwa [mul_inv_cancel] at h0
  filter_upwards [h_mult h_img] with Λ hΛ
  obtain ⟨x, hx, hxe⟩ := hΛ
  refine ⟨x, ?_, hUeq x hx⟩
  rw [map_mul, ← local_chart_eq, hxe, inv_mul_cancel_right]

lemma complex_covariance_of_const (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (n : ℕ)
    (h_const : ∀ (α : Fin n → ι) (w : Fin n → Fin 4 → ℂ), E.H n α w = E.H n α 0)
    (A B : SL2C) (α : Fin n → ι) :
    E.H n α 0 = ∑ β : Fin n → ι, (∏ i, R.σ (A, B) (α i) (β i)) * E.H n β 0 := by
  let z := tubeBasePoint n
  have hz_tube : z ∈ forward_tube_n n := tubeBasePoint_mem_forward_tube_n n
  let D := orbit_domain 0 0
  have hD_conn : IsConnected D := is_connected_orbit_domain 0 0 forward_tube_zero_mem
  have hD_open : IsOpen D := orbit_domain_isOpen 0 0
  let u : Set SpecialSpecialComplexLorentzGroup :=
    {Λ | Λ ∈ D ∧ ∃ g, spinorPhi g = Λ ∧ ∀ α, dd R W E n z g α = 0}
  let v : Set SpecialSpecialComplexLorentzGroup := D \ u
  have hu_open : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro Λ0 ⟨hΛ0D, g0, hg0, hd0⟩
    subst hg0
    have h_loc := local_nbhd_of_const R W E h_cov n h_const g0
    have h_D : D ∈ 𝓝 (spinorPhi g0) := hD_open.mem_nhds hΛ0D
    filter_upwards [h_loc, h_D] with Λ ⟨x, hΛx, hx0⟩ hD
    refine ⟨hD, gcart x * g0, hΛx.symm, ?_⟩
    intro α'
    rw [dd_mul]
    have h1 : E.H n α' (spinorPhi (gcart x) • (spinorPhi g0 • z)) -
        ∑ β, Tm R n (gcart x) α' β * E.H n β (spinorPhi g0 • z) =
        vector_bhw_diff R W E n (spinorPhi g0 • z) α' x := rfl
    rw [h1, hx0 α']
    simp [hd0]
  have hv_open : IsOpen v := by
    rw [isOpen_iff_mem_nhds]
    rintro Λ1 ⟨hΛ1D, hΛ1u⟩
    obtain ⟨g1, hg1⟩ := spinorPhi_surjective Λ1
    subst hg1
    have h_loc := local_nbhd_of_const R W E h_cov n h_const g1
    have h_D : D ∈ 𝓝 (spinorPhi g1) := hD_open.mem_nhds hΛ1D
    filter_upwards [h_loc, h_D] with Λ ⟨x, hΛx, hx0⟩ hD
    refine ⟨hD, ?_⟩
    rintro ⟨_, g', hg', hd'⟩
    apply hΛ1u
    refine ⟨hΛ1D, g1, rfl, ?_⟩
    have hphi : spinorPhi (gcart x * g1) = spinorPhi g' := by rw [← hΛx, hg']
    have hzero : ∀ α', dd R W E n z (gcart x * g1) α' = 0 := by
      intro α'
      rw [dd_eq_of_phi_eq R W E h_cov n z hz_tube _ _ hphi.symm α']
      exact hd' α'
    have hzero' : ∀ α', ∑ β, Tm R n (gcart x) α' β * dd R W E n z g1 β = 0 := by
      intro α'
      have := hzero α'
      rw [dd_mul] at this
      have h1 : E.H n α' (spinorPhi (gcart x) • (spinorPhi g1 • z)) -
          ∑ β, Tm R n (gcart x) α' β * E.H n β (spinorPhi g1 • z) =
          vector_bhw_diff R W E n (spinorPhi g1 • z) α' x := rfl
      rw [h1, hx0 α', zero_add] at this
      exact this
    exact Tm_injective R n (gcart x) _ hzero'
  have huv : Disjoint u v := by
    rw [Set.disjoint_iff]
    rintro Λ ⟨hu, hv⟩
    exact hv.2 hu
  have h_union : D ⊆ u ∪ v := by
    intro Λ hΛ
    by_cases h : Λ ∈ u
    · exact Or.inl h
    · exact Or.inr ⟨hΛ, h⟩
  have h_nonempty : (D ∩ u).Nonempty := by
    have h1 : (1 : SpecialSpecialComplexLorentzGroup) ∈ D := mem_orbit_domain_zero 1
    refine ⟨1, h1, h1, 1, map_one _, ?_⟩
    intro α'
    unfold dd
    have e : (1 : SpecialSpecialComplexLorentzGroup) • z = z := one_smul _ z
    rw [map_one, e]
    simp [Tm_one]
  have h_sub : D ⊆ u :=
    hD_conn.isPreconnected.subset_left_of_subset_union hu_open hv_open huv h_union h_nonempty
  have hmem : spinorPhi (A, B) ∈ u := h_sub (mem_orbit_domain_zero (spinorPhi (A, B)))
  obtain ⟨_, g, hg, hd⟩ := hmem
  have h_dd := dd_eq_of_phi_eq R W E h_cov n z hz_tube g (A, B) hg α
  rw [hd α] at h_dd
  unfold dd Tm at h_dd
  have h_eq := sub_eq_zero.mp h_dd
  simp_rw [h_const] at h_eq
  exact h_eq

theorem vladimirov_H_zero_complexCovariant (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (n : ℕ) (A B : SL2C) (α : Fin n → ι) :
    vladimirov_H W n α 0 =
      ∑ β : Fin n → ι, (∏ i, R.σ (A, B) (α i) (β i)) * vladimirov_H W n β 0 :=
  complex_covariance_of_const R W
    (vladimirovTubeExtension R W hspec hP)
    (vladimirov_tubeCovariant R W hspec hP)
    n (vladimirov_H_eq_zero_eval hspec n) A B α

theorem vladimirov_H_complexCovariant_all (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (n : ℕ) (A B : SL2C) (z w : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    vladimirov_H W n α z =
      ∑ β : Fin n → ι, (∏ i, R.σ (A, B) (α i) (β i)) * vladimirov_H W n β w := by
  rw [vladimirov_H_eq_zero_eval hspec n α z]
  simp_rw [vladimirov_H_eq_zero_eval hspec n _ w]
  exact vladimirov_H_zero_complexCovariant R W hspec hP n A B α

def revIndexEquiv (n : ℕ) (ι : Type*) : (Fin n → ι) ≃ (Fin n → ι) where
  toFun β := β ∘ Fin.rev
  invFun β := β ∘ Fin.rev
  left_inv β := by ext i; simp [Fin.rev_rev]
  right_inv β := by ext i; simp [Fin.rev_rev]

omit [Fintype ι] [DecidableEq ι] in
lemma prod_rev_comp (n : ℕ) (M : ι → ι → ℂ) (α β : Fin n → ι) :
    (∏ i : Fin n, M (α (Fin.rev i)) (β (Fin.rev i))) = ∏ i : Fin n, M (α i) (β i) :=
  Equiv.prod_comp Fin.revPerm (fun i => M (α i) (β i))

omit [DecidableEq ι] in
lemma sum_prod_revIndex (n : ℕ) (M : ι → ι → ℂ) (F : (Fin n → ι) → ℂ) (α : Fin n → ι) :
    (∑ β : Fin n → ι, (∏ i : Fin n, M ((α ∘ Fin.rev) i) (β i)) * F β) =
      ∑ β : Fin n → ι, (∏ i : Fin n, M (α i) (β i)) * F (β ∘ Fin.rev) := by
  rw [← (revIndexEquiv n ι).sum_comp]
  apply Finset.sum_congr rfl
  intro β _
  change (∏ i : Fin n, M (α (Fin.rev i)) (β (Fin.rev i))) * F (β ∘ Fin.rev) =
    (∏ i : Fin n, M (α i) (β i)) * F (β ∘ Fin.rev)
  rw [prod_rev_comp n M α β]

theorem vladimirov_tube_pct_theorem (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W)
    (n : ℕ) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) (α : Fin n → ι) :
    vladimirov_H W n α (-(z ∘ Fin.rev)) =
      η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι,
          (∏ i, R.σ (-1, 1) (α i) (β i)) * vladimirov_H W n (β ∘ Fin.rev) z := by
  have h_loc := vladimirov_tubeWeakLocality R W hspec hP hloc n α z hz
  change vladimirov_H W n α (-(z ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) * vladimirov_H W n (α ∘ Fin.rev) z at h_loc
  rw [h_loc,
      vladimirov_H_complexCovariant_all R W hspec hP n (-1) 1 z z (α ∘ Fin.rev),
      sum_prod_revIndex n (fun a b => R.σ (-1, 1) a b) (fun β => vladimirov_H W n β z) α]

def WightmanPCT (η : ℂ) (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
    (∀ x : Fin n → Fin 4 → ℝ, f' (fun i => -x (Fin.rev i)) = f x) →
    W n α f =
      η ^ (n * (n - 1) / 2) *
        ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * W n (β ∘ Fin.rev) f'

theorem wightman_pct_theorem (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W) :
    WightmanPCT η R W := by
  intro n α f f' hf'
  have h_pct_z := vladimirov_tube_pct_theorem R W hspec hP hloc n
    (tubeBasePoint n) (tubeBasePoint_mem_forward_tube_n n) α
  rw [vladimirov_H_eq_zero_eval hspec n α (-(tubeBasePoint n ∘ Fin.rev))] at h_pct_z
  simp_rw [vladimirov_H_eq_zero_eval hspec n _ (tubeBasePoint n)] at h_pct_z
  rw [W_n_eq_vladimirov_H_zero_mul_integral hspec n α f]
  simp_rw [W_n_eq_vladimirov_H_zero_mul_integral hspec n _ f']
  have h_int : (∫ x, f x) = ∫ x, f' x := by
    have h_f_eq : (fun x : Fin n → Fin 4 → ℝ => f x) =
        (fun x => f' (fun i => -x (Fin.rev i))) := by
      ext x
      exact (hf' x).symm
    rw [h_f_eq]
    exact integral_comp_pct n f'
  rw [h_pct_z, h_int, mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro β _
  ring

theorem weakLocality_of_wightman_pct (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (hpct : WightmanPCT η R W) :
    WeakLocality η W := by
  apply weakLocality_of_vladimirov_tubeWeakLocality R W hspec hP
  intro n α z _hz
  change vladimirov_H W n α (-(z ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) * vladimirov_H W n (α ∘ Fin.rev) z
  rw [vladimirov_H_eq_zero_eval hspec n α (-(z ∘ Fin.rev)),
      vladimirov_H_eq_zero_eval hspec n (α ∘ Fin.rev) z]
  let f := jostSchwartz n
  let f' := schwartzPCTCLM n f
  have hf'_pct : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => -x (Fin.rev i)) = f x := by
    intro x
    dsimp [f']
    congr 1
    ext i k
    simp [Fin.rev_rev]
  have hW := hpct n α f f' hf'_pct
  rw [W_n_eq_vladimirov_H_zero_mul_integral hspec n α f] at hW
  simp_rw [W_n_eq_vladimirov_H_zero_mul_integral hspec n _ f'] at hW
  have h_int_eq : (∫ x, f' x) = ∫ x, f x :=
    integral_comp_pct n f
  rw [h_int_eq] at hW
  have h_factor :
      (∑ β : Fin n → ι,
        (∏ i, R.σ (-1, 1) (α i) (β i)) * (vladimirov_H W n (β ∘ Fin.rev) 0 * ∫ x, f x)) =
      (∑ β : Fin n → ι,
        (∏ i, R.σ (-1, 1) (α i) (β i)) * vladimirov_H W n (β ∘ Fin.rev) 0) * ∫ x, f x := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro β _
    ring
  rw [h_factor, ← mul_assoc] at hW
  have h_cancel := mul_right_cancel₀ (integral_jostSchwartz_ne_zero n) hW
  have h_cov := vladimirov_H_zero_complexCovariant R W hspec hP n (-1) 1 (α ∘ Fin.rev)
  rw [sum_prod_revIndex n (fun a b => R.σ (-1, 1) a b) (fun β => vladimirov_H W n β 0) α] at h_cov
  rw [h_cancel, ← h_cov]

theorem wightman_pct_iff_weakLocality (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ} (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) :
    WeakLocality η W ↔ WightmanPCT η R W :=
  ⟨wightman_pct_theorem R W hspec hP, weakLocality_of_wightman_pct R W hspec hP⟩

lemma sigma_pt_mul_sigma_tp (R : HolomorphicLorentzRep ι) :
    R.σ (-1, 1) * R.σ (1, -1) = R.σ (-1, -1) := by
  rw [← map_mul]
  congr 1
  ext <;> simp

lemma sigma_tp_mul_sigma_pt (R : HolomorphicLorentzRep ι) :
    R.σ (1, -1) * R.σ (-1, 1) = R.σ (-1, -1) := by
  rw [← map_mul]
  congr 1
  ext <;> simp

theorem sigma_pt_mul_sigma_tp_eq_spinParity (R : HolomorphicLorentzRep ι) (ε : ℂ)
    (hε : R.HasSpinParity ε) :
    R.σ (-1, 1) * R.σ (1, -1) = ε • (1 : Matrix ι ι ℂ) := by
  rw [sigma_pt_mul_sigma_tp, hε.1]

theorem sigma_tp_mul_sigma_pt_eq_spinParity (R : HolomorphicLorentzRep ι) (ε : ℂ)
    (hε : R.HasSpinParity ε) :
    R.σ (1, -1) * R.σ (-1, 1) = ε • (1 : Matrix ι ι ℂ) := by
  rw [sigma_tp_mul_sigma_pt, hε.1]

lemma starStructure_intertwine_pt {R : HolomorphicLorentzRep ι} (S : StarStructure R) :
    S.C * R.σ (-1, 1) = (R.σ (1, -1)).map star * S.C := by
  have h := S.intertwine (-1) 1
  have h1 : sl2c_conj (1 : SL2C) = 1 := sl2c_conj_one
  have h2 : sl2c_conj (-1 : SL2C) = -1 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2c_conj]
  rwa [h1, h2] at h

lemma two_mul_two_sub_one_div_two : 2 * (2 - 1) / 2 = 1 := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma tubeWeakLocality_two {W : WightmanFamily ι} {η : ℂ} {E : TubeExtension W}
    (h_tloc : TubeWeakLocality η E)
    (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ) (hz : z ∈ forward_tube_n 2) :
    E.H 2 α (-(z ∘ Fin.rev)) = η * E.H 2 (α ∘ Fin.rev) z := by
  have h := h_tloc 2 α z hz
  rwa [two_mul_two_sub_one_div_two, pow_one] at h

omit [Fintype ι] [DecidableEq ι] in
lemma weakLocality_two {W : WightmanFamily ι} {η : ℂ}
    (hloc : WeakLocality η W)
    (α : Fin 2 → ι) (f f' : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ)
    (hf_jost : tsupport (f : (Fin 2 → Fin 4 → ℝ) → ℂ) ⊆ jost_points_n 2)
    (hf'_rev : ∀ x : Fin 2 → Fin 4 → ℝ, f' (fun i => x (Fin.rev i)) = f x) :
    W 2 α f = η * W 2 (α ∘ Fin.rev) f' := by
  have h := hloc 2 α f f' hf_jost hf'_rev
  rwa [two_mul_two_sub_one_div_two, pow_one] at h

def spacetimeFlatLinearEquiv (n : ℕ) :
    (Fin n → Fin 4 → ℝ) ≃ₗ[ℝ] (Fin (n * 4) → ℝ) where
  toFun x p := x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y i μ := y (finProdFinEquiv (i, μ))
  left_inv x := by
    ext i μ
    simp
  right_inv y := by
    ext p
    dsimp only
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

noncomputable def spacetimeFlatCLE (n : ℕ) :
    (Fin n → Fin 4 → ℝ) ≃L[ℝ] (Fin (n * 4) → ℝ) :=
  (spacetimeFlatLinearEquiv n).toContinuousLinearEquiv

@[simp]
lemma spacetimeFlatCLE_apply (n : ℕ) (x : Fin n → Fin 4 → ℝ) (p : Fin (n * 4)) :
    spacetimeFlatCLE n x p = x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl

@[simp]
lemma spacetimeFlatCLE_symm_apply (n : ℕ) (y : Fin (n * 4) → ℝ) (i : Fin n) (μ : Fin 4) :
    (spacetimeFlatCLE n).symm y i μ = y (finProdFinEquiv (i, μ)) := rfl

lemma norm_spacetimeFlatCLE (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    ‖spacetimeFlatCLE n x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun p => ?_)
    exact (norm_le_pi_norm (x (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2).trans
      (norm_le_pi_norm x (finProdFinEquiv.symm p).1)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (spacetimeFlatCLE n x))).mpr (fun i => ?_)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (spacetimeFlatCLE n x))).mpr (fun μ => ?_)
    have h_eq : x i μ = spacetimeFlatCLE n x (finProdFinEquiv (i, μ)) := by simp
    rw [h_eq]
    exact norm_le_pi_norm (spacetimeFlatCLE n x) (finProdFinEquiv (i, μ))

lemma norm_spacetimeFlatCLE_symm (n : ℕ) (y : Fin (n * 4) → ℝ) :
    ‖(spacetimeFlatCLE n).symm y‖ = ‖y‖ := by
  have h := norm_spacetimeFlatCLE n ((spacetimeFlatCLE n).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

lemma measurePreserving_spacetimeFlatCLE (n : ℕ) :
    MeasurePreserving (spacetimeFlatCLE n) volume volume where
  measurable := (spacetimeFlatCLE n).continuous.measurable
  map_eq := by
    refine (MeasureTheory.Measure.pi_eq fun s hs => ?_).symm
    rw [MeasureTheory.Measure.map_apply (spacetimeFlatCLE n).continuous.measurable
        (MeasurableSet.univ_pi hs)]
    have h_pre : (spacetimeFlatCLE n) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin n => Set.univ.pi
          (fun μ : Fin 4 => s (finProdFinEquiv (i, μ)))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        spacetimeFlatCLE_apply]
      constructor
      · intro h i μ
        simpa using h (finProdFinEquiv (i, μ))
      · intro h p
        have hp := h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
        rwa [Prod.mk.eta, Equiv.apply_symm_apply] at hp
    rw [h_pre, MeasureTheory.volume_pi_pi]
    simp_rw [MeasureTheory.volume_pi_pi]
    rw [← Fintype.prod_prod_type (fun q : Fin n × Fin 4 => volume (s (finProdFinEquiv q)))]
    exact finProdFinEquiv.prod_comp (fun p => volume (s p))

lemma integral_comp_spacetimeFlatCLE (n : ℕ) (g : (Fin (n * 4) → ℝ) → ℂ) :
    (∫ x : Fin n → Fin 4 → ℝ, g (spacetimeFlatCLE n x)) = ∫ y : Fin (n * 4) → ℝ, g y := by
  have h_mp := measurePreserving_spacetimeFlatCLE n
  have h_emb : MeasurableEmbedding (spacetimeFlatCLE n) :=
    (spacetimeFlatCLE n).toHomeomorph.isClosedEmbedding.measurableEmbedding
  exact h_mp.integral_comp h_emb g

lemma spacetimeFlatCLE_C_coeReal (n : ℕ) (x : Fin n → Fin 4 → ℝ) :
    spacetimeFlatCLE_C n (coeReal n x) = fun p => (spacetimeFlatCLE n x p : ℂ) := rfl

lemma spacetimeFlatCLE_C_symm_ofReal (n : ℕ) (u : Fin (n * 4) → ℝ) :
    (spacetimeFlatCLE_C n).symm (fun p => (u p : ℂ)) = coeReal n ((spacetimeFlatCLE n).symm u) :=
  rfl

def forwardTubeConeFlat (n : ℕ) : Set (Fin (n * 4) → ℝ) :=
  { y | ∀ (i : Fin n) (hi : i.val + 1 < n),
    (fun k => -((spacetimeFlatCLE n).symm y i k -
      (spacetimeFlatCLE n).symm y ⟨i.val + 1, hi⟩ k)) ∈ forward_light_cone }

lemma mem_tubeDomain_forwardTubeConeFlat_iff (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    spacetimeFlatCLE_C n z ∈ TubeDomain (forwardTubeConeFlat n) ↔
      z ∈ forward_tube_n n := by
  change (fun p => (spacetimeFlatCLE_C n z p).im) ∈ forwardTubeConeFlat n ↔
    z ∈ forward_tube_n n
  have h_im : ∀ i k,
      (spacetimeFlatCLE n).symm (fun p => (spacetimeFlatCLE_C n z p).im) i k = (z i k).im := by
    intro i k
    rw [spacetimeFlatCLE_symm_apply, spacetimeFlatCLE_C_apply, Equiv.symm_apply_apply]
  simp only [forwardTubeConeFlat, forward_tube_n, Set.mem_ofPred_eq, Pi.sub_apply,
    Complex.sub_im, h_im]

lemma symm_mem_forward_tube_of_mem_tubeDomain (n : ℕ) {w : Fin (n * 4) → ℂ}
    (hw : w ∈ TubeDomain (forwardTubeConeFlat n)) :
    (spacetimeFlatCLE_C n).symm w ∈ forward_tube_n n := by
  rw [← mem_tubeDomain_forwardTubeConeFlat_iff n]
  simpa using hw

lemma mem_tubeDomain_neg_forwardTubeConeFlat_iff (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    spacetimeFlatCLE_C n z ∈
      TubeDomain ((fun y => -y) '' forwardTubeConeFlat n) ↔
      z ∈ backward_tube_n n := by
  rw [← neg_mem_forward_tube_n_iff n z, ← mem_tubeDomain_forwardTubeConeFlat_iff n (-z)]
  change (fun p => (spacetimeFlatCLE_C n z p).im) ∈ (fun y => -y) '' forwardTubeConeFlat n ↔
    (fun p => (spacetimeFlatCLE_C n (-z) p).im) ∈ forwardTubeConeFlat n
  have h_neg : (fun p => (spacetimeFlatCLE_C n (-z) p).im) =
      -(fun p => (spacetimeFlatCLE_C n z p).im) := by
    ext p
    simp
  rw [h_neg]
  constructor
  · rintro ⟨y, hy, hy_eq⟩
    have h1 : -(fun p => (spacetimeFlatCLE_C n z p).im) = y := by
      rw [← hy_eq, neg_neg]
    rwa [h1]
  · intro hy
    refine ⟨-(fun p => (spacetimeFlatCLE_C n z p).im), hy, ?_⟩
    simp

lemma symm_rev_mem_forward_tube_of_mem_neg_tubeDomain (n : ℕ) {w : Fin (n * 4) → ℂ}
    (hw : w ∈ TubeDomain ((fun y => -y) '' forwardTubeConeFlat n)) :
    (((spacetimeFlatCLE_C n).symm w) ∘ Fin.rev) ∈ forward_tube_n n := by
  have h_back : (spacetimeFlatCLE_C n).symm w ∈ backward_tube_n n := by
    rw [← mem_tubeDomain_neg_forwardTubeConeFlat_iff n]
    simpa using hw
  have h_neg : -((spacetimeFlatCLE_C n).symm w) ∈ forward_tube_n n :=
    (neg_mem_forward_tube_n_iff n _).mpr h_back
  have h_nr := neg_rev_mem_forward_tube_n n (-((spacetimeFlatCLE_C n).symm w)) h_neg
  have h_eq : -((-((spacetimeFlatCLE_C n).symm w)) ∘ Fin.rev) =
      (((spacetimeFlatCLE_C n).symm w) ∘ Fin.rev) := by
    ext i μ
    simp
  rwa [h_eq] at h_nr

lemma isOpen_forwardTubeConeFlat (n : ℕ) :
    IsOpen (forwardTubeConeFlat n) := by
  let emb : (Fin (n * 4) → ℝ) → (Fin n → Fin 4 → ℂ) :=
    fun y i k => Complex.I * (((spacetimeFlatCLE n).symm y i k : ℝ) : ℂ)
  have hemb_cont : Continuous emb := by
    refine continuous_pi (fun i => continuous_pi (fun k => ?_))
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_apply k).comp ((continuous_apply i).comp (spacetimeFlatCLE n).symm.continuous)))
  have h_eq : forwardTubeConeFlat n = emb ⁻¹' forward_tube_n n := by
    ext y
    have h_im : ∀ (i : Fin n) (hi : i.val + 1 < n) (k : Fin 4),
        -((Complex.I * (((spacetimeFlatCLE n).symm y i k : ℝ) : ℂ) -
          Complex.I * (((spacetimeFlatCLE n).symm y ⟨i.val + 1, hi⟩ k : ℝ) : ℂ)).im) =
        -((spacetimeFlatCLE n).symm y i k -
          (spacetimeFlatCLE n).symm y ⟨i.val + 1, hi⟩ k) := by
      intro i hi k
      simp [Complex.sub_im, Complex.mul_im]
    simp only [forwardTubeConeFlat, forward_tube_n, emb, Set.mem_ofPred_eq, Set.mem_preimage,
      Pi.sub_apply, h_im]
  rw [h_eq]
  exact (forward_tube_n_isOpen n).preimage hemb_cont

lemma convex_forwardTubeConeFlat (n : ℕ) :
    Convex ℝ (forwardTubeConeFlat n) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab i hi
  have h_lin :
      (fun k => -((spacetimeFlatCLE n).symm (a • y₁ + b • y₂) i k -
        (spacetimeFlatCLE n).symm (a • y₁ + b • y₂) ⟨i.val + 1, hi⟩ k)) =
      a • (fun k => -((spacetimeFlatCLE n).symm y₁ i k -
        (spacetimeFlatCLE n).symm y₁ ⟨i.val + 1, hi⟩ k)) +
      b • (fun k => -((spacetimeFlatCLE n).symm y₂ i k -
        (spacetimeFlatCLE n).symm y₂ ⟨i.val + 1, hi⟩ k)) := by
    ext k
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h_lin]
  exact forward_light_cone_convex (hy₁ i hi) (hy₂ i hi) ha hb hab

lemma smul_mem_forwardTubeConeFlat (n : ℕ) {t : ℝ} (ht : 0 < t)
    {y : Fin (n * 4) → ℝ} (hy : y ∈ forwardTubeConeFlat n) :
    t • y ∈ forwardTubeConeFlat n := by
  intro i hi
  have h_lin :
      (fun k => -((spacetimeFlatCLE n).symm (t • y) i k -
        (spacetimeFlatCLE n).symm (t • y) ⟨i.val + 1, hi⟩ k)) =
      t • (fun k => -((spacetimeFlatCLE n).symm y i k -
        (spacetimeFlatCLE n).symm y ⟨i.val + 1, hi⟩ k)) := by
    ext k
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h_lin]
  exact forward_light_cone_smul t ht _ (hy i hi)

noncomputable def tubeBaseImFlat (n : ℕ) : Fin (n * 4) → ℝ :=
  spacetimeFlatCLE n (fun i k => (i.val : ℝ) * unit_time_vector k)

lemma tubeBaseImFlat_mem_forwardTubeConeFlat (n : ℕ) :
    tubeBaseImFlat n ∈ forwardTubeConeFlat n := by
  have h_mem := (mem_tubeDomain_forwardTubeConeFlat_iff n (tubeBasePoint n)).mpr
    (tubeBasePoint_mem_forward_tube_n n)
  have h_eq : (fun p => (spacetimeFlatCLE_C n (tubeBasePoint n) p).im) = tubeBaseImFlat n := by
    ext p
    simp [tubeBaseImFlat, tubeBasePoint]
  rwa [← h_eq]

lemma zero_mem_closure_forwardTubeConeFlat (n : ℕ) :
    (0 : Fin (n * 4) → ℝ) ∈ closure (forwardTubeConeFlat n) := by
  have h_tend : Tendsto (fun t : ℝ => t • tubeBaseImFlat n) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t • tubeBaseImFlat n) (𝓝 0) (𝓝 ((0 : ℝ) • tubeBaseImFlat n)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h_tend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact smul_mem_forwardTubeConeFlat n ht (tubeBaseImFlat_mem_forwardTubeConeFlat n)

noncomputable def jostBallFlatOpens (n : ℕ) : TopologicalSpace.Opens (Fin (n * 4) → ℝ) :=
  ⟨Metric.ball (spacetimeFlatCLE n (jostCenter n)) (1 / 4), Metric.isOpen_ball⟩

lemma jostCenterFlat_mem_jostBallFlatOpens (n : ℕ) :
    spacetimeFlatCLE n (jostCenter n) ∈ jostBallFlatOpens n :=
  Metric.mem_ball_self (by norm_num)

lemma jostBallFlatOpens_nonempty (n : ℕ) :
    (jostBallFlatOpens n : Set (Fin (n * 4) → ℝ)).Nonempty :=
  ⟨spacetimeFlatCLE n (jostCenter n), jostCenterFlat_mem_jostBallFlatOpens n⟩

lemma symm_mem_jost_points_of_mem_jostBallFlat (n : ℕ) {u : Fin (n * 4) → ℝ}
    (hu : u ∈ jostBallFlatOpens n) :
    (spacetimeFlatCLE n).symm u ∈ jost_points_n n := by
  apply ball_jostCenter_subset_jost_points_n n
  rw [Metric.mem_ball, dist_eq_norm]
  have hu' : ‖u - spacetimeFlatCLE n (jostCenter n)‖ < 1 / 4 := by
    simpa [jostBallFlatOpens, Metric.mem_ball, dist_eq_norm] using hu
  have h_sub : (spacetimeFlatCLE n).symm u - jostCenter n =
      (spacetimeFlatCLE n).symm (u - spacetimeFlatCLE n (jostCenter n)) := by
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
  rw [h_sub, norm_spacetimeFlatCLE_symm]
  exact hu'

noncomputable def schwartzFlatCLM (n : ℕ) :
    SchwartzMap (Fin (n * 4) → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spacetimeFlatCLE n)

@[simp]
lemma schwartzFlatCLM_apply (n : ℕ) (ψ : SchwartzMap (Fin (n * 4) → ℝ) ℂ)
    (x : Fin n → Fin 4 → ℝ) :
    schwartzFlatCLM n ψ x = ψ (spacetimeFlatCLE n x) := rfl

noncomputable def wightmanFlatTD (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι) :
    TemperedDistribution (Fin (n * 4) → ℝ) ℂ :=
  (W n α).comp (schwartzFlatCLM n)

noncomputable def wightmanRevFlatTD (η : ℂ) (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι) :
    TemperedDistribution (Fin (n * 4) → ℝ) ℂ :=
  (η ^ (n * (n - 1) / 2)) •
    ((W n (α ∘ Fin.rev)).comp ((schwartzRevCLM n).comp (schwartzFlatCLM n)))

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanFlatTD_apply (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι)
    (ψ : SchwartzMap (Fin (n * 4) → ℝ) ℂ) :
    wightmanFlatTD W n α ψ = W n α (schwartzFlatCLM n ψ) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma wightmanRevFlatTD_apply (η : ℂ) (W : WightmanFamily ι) (n : ℕ) (α : Fin n → ι)
    (ψ : SchwartzMap (Fin (n * 4) → ℝ) ℂ) :
    wightmanRevFlatTD η W n α ψ =
      η ^ (n * (n - 1) / 2) * W n (α ∘ Fin.rev) (schwartzRevCLM n (schwartzFlatCLM n ψ)) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem weakLocality_equalOn_jostBallFlat {η : ℂ} {W : WightmanFamily ι}
    (hloc : WeakLocality η W) (n : ℕ) (α : Fin n → ι) :
    Distribution.EqualOn (jostBallFlatOpens n)
      (Distribution.temperedToDistribution (jostBallFlatOpens n) (wightmanFlatTD W n α))
      (Distribution.temperedToDistribution (jostBallFlatOpens n) (wightmanRevFlatTD η W n α))
      (jostBallFlatOpens n) subset_rfl := by
  refine Distribution.equalOn_temperedToDistribution_of_schwartz_eq subset_rfl (fun ψ hψ => ?_)
  rw [wightmanFlatTD_apply, wightmanRevFlatTD_apply]
  refine hloc n α (schwartzFlatCLM n ψ) (schwartzRevCLM n (schwartzFlatCLM n ψ)) ?_ ?_
  · intro x hx
    have h_cl : IsClosed ((spacetimeFlatCLE n) ⁻¹' tsupport (fun u => ψ u)) :=
      (isClosed_tsupport _).preimage (spacetimeFlatCLE n).continuous
    have h_sub : Function.support (schwartzFlatCLM n ψ : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
        (spacetimeFlatCLE n) ⁻¹' tsupport (fun u => ψ u) :=
      fun y hy => subset_tsupport (fun u => ψ u) hy
    have hu : spacetimeFlatCLE n x ∈ jostBallFlatOpens n :=
      hψ ((closure_minimal h_sub h_cl) hx)
    have h_symm := symm_mem_jost_points_of_mem_jostBallFlat n hu
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h_symm
  · intro x
    simp only [schwartzRevCLM_apply]
    congr 1
    ext i μ
    simp [Fin.rev_rev]

noncomputable def tubeForwardFlat {W : WightmanFamily ι} (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι) (w : Fin (n * 4) → ℂ) : ℂ :=
  E.H n α ((spacetimeFlatCLE_C n).symm w)

noncomputable def tubeBackwardRevFlat (η : ℂ) {W : WightmanFamily ι} (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι) (w : Fin (n * 4) → ℂ) : ℂ :=
  η ^ (n * (n - 1) / 2) * E.H n (α ∘ Fin.rev) (((spacetimeFlatCLE_C n).symm w) ∘ Fin.rev)

omit [Fintype ι] [DecidableEq ι] in
lemma differentiableOn_tubeForwardFlat {W : WightmanFamily ι} (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι) :
    DifferentiableOn ℂ (tubeForwardFlat E n α)
      (TubeDomain (forwardTubeConeFlat n)) := by
  have h_an : AnalyticOnNhd ℂ (tubeForwardFlat E n α)
      (TubeDomain (forwardTubeConeFlat n)) := by
    intro w hw
    have hw_tube : (spacetimeFlatCLE_C n).symm w ∈ forward_tube_n n :=
      symm_mem_forward_tube_of_mem_tubeDomain n hw
    have hH : AnalyticAt ℂ (E.H n α) ((spacetimeFlatCLE_C n).symm w) :=
      (E.analytic n α).analyticAt ((forward_tube_n_isOpen n).mem_nhds hw_tube)
    exact hH.comp ((spacetimeFlatCLE_C n).symm.toContinuousLinearMap.analyticAt w)
  exact h_an.differentiableOn

omit [Fintype ι] [DecidableEq ι] in
lemma differentiableOn_tubeBackwardRevFlat (η : ℂ) {W : WightmanFamily ι} (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι) :
    DifferentiableOn ℂ (tubeBackwardRevFlat η E n α)
      (TubeDomain ((fun y => -y) '' forwardTubeConeFlat n)) := by
  let revCLM : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => z ∘ Fin.rev
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let gCLM : (Fin (n * 4) → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    revCLM.comp (spacetimeFlatCLE_C n).symm.toContinuousLinearMap
  have h_an : AnalyticOnNhd ℂ (tubeBackwardRevFlat η E n α)
      (TubeDomain ((fun y => -y) '' forwardTubeConeFlat n)) := by
    intro w hw
    have hw_tube : gCLM w ∈ forward_tube_n n :=
      symm_rev_mem_forward_tube_of_mem_neg_tubeDomain n hw
    have hH : AnalyticAt ℂ (E.H n (α ∘ Fin.rev)) (gCLM w) :=
      (E.analytic n (α ∘ Fin.rev)).analyticAt ((forward_tube_n_isOpen n).mem_nhds hw_tube)
    exact analyticAt_const.mul (hH.comp (gCLM.analyticAt w))
  exact h_an.differentiableOn

omit [Fintype ι] [DecidableEq ι] in
lemma entire_W_eq_integral_of_hasCompactSupport {W : WightmanFamily ι} (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (z : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) z)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf_supp : HasCompactSupport (fun x => f x)) :
    W n α f = ∫ x : Fin n → Fin 4 → ℝ, E.H n α (coeReal n x) * f x := by
  let v := unit_time_vector
  have hv : v ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
  let line : ℝ → (Fin n → Fin 4 → ℝ) → (Fin n → Fin 4 → ℂ) :=
    fun t x i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)
  have hH_cont : Continuous (E.H n α) :=
    continuous_iff_continuousAt.mpr (fun z => (h_entire n α z).continuousAt)
  have hline_cont : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) => line p.1 p.2) := by
    refine continuous_pi (fun i => continuous_pi (fun k => ?_))
    have h1 : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) => (p.2 i k : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply k).comp
        ((continuous_apply i).comp continuous_snd))
    have h2 : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) =>
        Complex.I * ((p.1 * (i : ℕ) * v k : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_fst.mul continuous_const).mul continuous_const))
    exact h1.add h2
  have h_norm_cont : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) => ‖E.H n α (line p.1 p.2)‖) :=
    continuous_norm.comp (hH_cont.comp hline_cont)
  let K : Set (Fin n → Fin 4 → ℝ) := tsupport (fun x => f x)
  have hS_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hf_supp
  rcases hS_comp.bddAbove_image h_norm_cont.continuousOn with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K, ‖E.H n α (line t x)‖ ≤ M := by
    intro t ht x hx
    exact (hM₀ ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_left M₀ 0)
  have h_dom : Tendsto
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, E.H n α (line t x) * f x)
      (𝓝[>] 0)
      (𝓝 (∫ x : Fin n → Fin 4 → ℝ, E.H n α (coeReal n x) * f x)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x => M * ‖f x‖) ?_ ?_ (f.integrable.norm.const_mul M) ?_
    · refine Filter.Eventually.of_forall (fun t => ?_)
      have ht_cont : Continuous (fun x => line t x) :=
        hline_cont.comp (continuous_const.prodMk continuous_id)
      exact ((hH_cont.comp ht_cont).mul f.continuous).aestronglyMeasurable
    · have h_nhds : Metric.ball (0 : ℝ) 1 ∩ Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        Filter.inter_mem
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
          self_mem_nhdsWithin
      filter_upwards [h_nhds] with t ⟨ht_ball, ht_pos⟩
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
        have ht_lt : |t| < 1 := by simpa [Real.dist_eq] using ht_ball
        have ht1 : t < 1 := (abs_lt.mp ht_lt).2
        exact ⟨le_of_lt ht_pos, le_of_lt ht1⟩
      refine Filter.Eventually.of_forall (fun x => ?_)
      by_cases hx : x ∈ K
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM_bound t ht_Icc x hx) (norm_nonneg (f x))
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hfx]
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have hx_cont : Continuous (fun t : ℝ => E.H n α (line t x) * f x) :=
        (hH_cont.comp (hline_cont.comp (continuous_id.prodMk continuous_const))).mul
          continuous_const
      have hx0 : E.H n α (line 0 x) * f x = E.H n α (coeReal n x) * f x := by
        congr 2
        ext i k
        simp [line, coeReal]
      rw [← hx0]
      exact (hx_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_bdy := E.boundary n α f v hv
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique h_bdy h_dom

omit [Fintype ι] [DecidableEq ι] in
lemma hasCompactSupport_schwartzFlatCLM (n : ℕ) {ψ : SchwartzMap (Fin (n * 4) → ℝ) ℂ}
    (hψ : HasCompactSupport (fun u => ψ u)) :
    HasCompactSupport (fun x => schwartzFlatCLM n ψ x) :=
  hψ.comp_homeomorph (spacetimeFlatCLE n).toHomeomorph

omit [Fintype ι] [DecidableEq ι] in
lemma hasCompactSupport_schwartzRevCLM (n : ℕ) {f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ}
    (hf : HasCompactSupport (fun x => f x)) :
    HasCompactSupport (fun x => schwartzRevCLM n f x) :=
  hf.comp_homeomorph (revCLE n).toHomeomorph

omit [Fintype ι] [DecidableEq ι] in
lemma entire_hasBoundaryValue_forwardTubeFlat {W : WightmanFamily ι} (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (z : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) z)
    (n : ℕ) (α : Fin n → ι) (Ω : TopologicalSpace.Opens (Fin (n * 4) → ℝ)) :
    Distribution.HasBoundaryValue Ω (tubeForwardFlat E n α) (forwardTubeConeFlat n)
      (Distribution.temperedToDistribution Ω (wightmanFlatTD W n α)) := by
  have hf_cont : Continuous (tubeForwardFlat E n α) := by
    have hH : Continuous (E.H n α) :=
      continuous_iff_continuousAt.mpr (fun z => (h_entire n α z).continuousAt)
    exact hH.comp (spacetimeFlatCLE_C n).symm.continuous
  have h_bv := Distribution.hasBoundaryValue_of_continuousOn Ω (forwardTubeConeFlat n)
    (tubeForwardFlat E n α) hf_cont.continuousOn
  have h_dist_eq : Distribution.ofLocallyIntegrableOn Ω
      (fun u => tubeForwardFlat E n α (fun p => (u p : ℂ))) =
      Distribution.temperedToDistribution Ω (wightmanFlatTD W n α) := by
    ext φ
    have hg_cont : ContinuousOn
        (fun u : Fin (n * 4) → ℝ => tubeForwardFlat E n α (fun p => (u p : ℂ))) Ω :=
      (hf_cont.comp (continuous_pi fun p =>
        Complex.continuous_ofReal.comp (continuous_apply p))).continuousOn
    rw [Distribution.ofLocallyIntegrableOn_apply
        (hg_cont.locallyIntegrableOn Ω.isOpen.measurableSet),
        Distribution.temperedToDistribution_apply, wightmanFlatTD_apply]
    let ψ := Distribution.testFunctionToSchwartzCLM Ω φ
    have hψ_supp : HasCompactSupport (fun u => ψ u) :=
      φ.hasCompactSupport'.comp_left Complex.ofReal_zero
    rw [entire_W_eq_integral_of_hasCompactSupport E h_entire n α (schwartzFlatCLM n ψ)
        (hasCompactSupport_schwartzFlatCLM n hψ_supp)]
    rw [← integral_comp_spacetimeFlatCLE n]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp [tubeForwardFlat, ψ]
    have h_symm :
        ((spacetimeFlatCLE_C n).symm fun p =>
          (x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℂ)) =
          coeReal n x :=
      (spacetimeFlatCLE_C n).symm_apply_apply (coeReal n x)
    rw [h_symm]
  rwa [← h_dist_eq]

omit [Fintype ι] [DecidableEq ι] in
lemma entire_hasBoundaryValue_backwardRevFlat (η : ℂ) {W : WightmanFamily ι} (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (z : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) z)
    (n : ℕ) (α : Fin n → ι) (Ω : TopologicalSpace.Opens (Fin (n * 4) → ℝ)) :
    Distribution.HasBoundaryValue Ω (tubeBackwardRevFlat η E n α)
      ((fun y => -y) '' forwardTubeConeFlat n)
      (Distribution.temperedToDistribution Ω (wightmanRevFlatTD η W n α)) := by
  have hf_cont : Continuous (tubeBackwardRevFlat η E n α) := by
    have hH : Continuous (E.H n (α ∘ Fin.rev)) :=
      continuous_iff_continuousAt.mpr (fun z => (h_entire n (α ∘ Fin.rev) z).continuousAt)
    have h_rev_cont : Continuous (fun z : Fin n → Fin 4 → ℂ => z ∘ Fin.rev) :=
      continuous_pi (fun i => continuous_apply (Fin.rev i))
    exact continuous_const.mul (hH.comp (h_rev_cont.comp (spacetimeFlatCLE_C n).symm.continuous))
  have h_bv := Distribution.hasBoundaryValue_of_continuousOn Ω
    ((fun y => -y) '' forwardTubeConeFlat n)
    (tubeBackwardRevFlat η E n α) hf_cont.continuousOn
  have h_dist_eq : Distribution.ofLocallyIntegrableOn Ω
      (fun u => tubeBackwardRevFlat η E n α (fun p => (u p : ℂ))) =
      Distribution.temperedToDistribution Ω (wightmanRevFlatTD η W n α) := by
    ext φ
    have hg_cont : ContinuousOn
        (fun u : Fin (n * 4) → ℝ => tubeBackwardRevFlat η E n α (fun p => (u p : ℂ))) Ω :=
      (hf_cont.comp (continuous_pi fun p =>
        Complex.continuous_ofReal.comp (continuous_apply p))).continuousOn
    rw [Distribution.ofLocallyIntegrableOn_apply
        (hg_cont.locallyIntegrableOn Ω.isOpen.measurableSet),
        Distribution.temperedToDistribution_apply, wightmanRevFlatTD_apply]
    let ψ := Distribution.testFunctionToSchwartzCLM Ω φ
    have hψ_supp : HasCompactSupport (fun u => ψ u) :=
      φ.hasCompactSupport'.comp_left Complex.ofReal_zero
    have hf_supp : HasCompactSupport (fun x => schwartzRevCLM n (schwartzFlatCLM n ψ) x) :=
      hasCompactSupport_schwartzRevCLM n (hasCompactSupport_schwartzFlatCLM n hψ_supp)
    rw [entire_W_eq_integral_of_hasCompactSupport E h_entire n (α ∘ Fin.rev)
        (schwartzRevCLM n (schwartzFlatCLM n ψ)) hf_supp]
    have h_rev_int := integral_comp_rev n (fun x : Fin n → Fin 4 → ℝ =>
      E.H n (α ∘ Fin.rev) (coeReal n x) * schwartzRevCLM n (schwartzFlatCLM n ψ) x)
    rw [← h_rev_int, ← MeasureTheory.integral_const_mul, ← integral_comp_spacetimeFlatCLE n]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp [tubeBackwardRevFlat, ψ]
    have h_symm :
        ((spacetimeFlatCLE_C n).symm fun p =>
          (x (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 : ℂ)) =
          coeReal n x :=
      (spacetimeFlatCLE_C n).symm_apply_apply (coeReal n x)
    have h_coe_rev : (coeReal n x ∘ Fin.rev) = coeReal n (fun i => x (Fin.rev i)) := rfl
    have h_inv_x : (fun i : Fin n => x (Fin.rev (Fin.rev i))) = x := by
      ext i μ
      simp [Fin.rev_rev]
    rw [h_symm, h_coe_rev, h_inv_x, mul_assoc]
  rwa [← h_dist_eq]

omit [Fintype ι] [DecidableEq ι] in
theorem entire_H_rev_of_weakLocality {η : ℂ} {W : WightmanFamily ι} (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (z : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) z)
    (hloc : WeakLocality η W)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    E.H n α z = η ^ (n * (n - 1) / 2) * E.H n (α ∘ Fin.rev) (z ∘ Fin.rev) := by
  let revCLM : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w => w ∘ Fin.rev
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let gCLM : (Fin (n * 4) → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    revCLM.comp (spacetimeFlatCLE_C n).symm.toContinuousLinearMap
  have hf_plus_an : AnalyticOnNhd ℂ (tubeForwardFlat E n α) Set.univ := fun w _ =>
    (h_entire n α ((spacetimeFlatCLE_C n).symm w)).comp
      ((spacetimeFlatCLE_C n).symm.toContinuousLinearMap.analyticAt w)
  have hf_minus_an : AnalyticOnNhd ℂ (tubeBackwardRevFlat η E n α) Set.univ := fun w _ =>
    analyticAt_const.mul ((h_entire n (α ∘ Fin.rev) (gCLM w)).comp (gCLM.analyticAt w))
  have h_bdy_eq : ∀ u ∈ jostBallFlatOpens n,
      tubeForwardFlat E n α (fun p => (u p : ℂ)) =
        tubeBackwardRevFlat η E n α (fun p => (u p : ℂ)) :=
    Distribution.eqOn_boundary_of_hasBoundaryValue_equalOn subset_rfl rfl
      (zero_mem_closure_forwardTubeConeFlat n)
      (hf_plus_an.continuousOn.mono (fun _ _ => Set.mem_univ _))
      (hf_minus_an.continuousOn.mono (fun _ _ => Set.mem_univ _))
      (entire_hasBoundaryValue_forwardTubeFlat E h_entire n α (jostBallFlatOpens n))
      (entire_hasBoundaryValue_backwardRevFlat η E h_entire n α (jostBallFlatOpens n))
      (weakLocality_equalOn_jostBallFlat hloc n α)
  have h_all : EqOn (tubeForwardFlat E n α) (tubeBackwardRevFlat η E n α) Set.univ :=
    Distribution.analyticOnNhd_eqOn_of_real_open isOpen_univ isPreconnected_univ
      hf_plus_an hf_minus_an
      (jostBallFlatOpens n).isOpen (jostBallFlatOpens_nonempty n)
      (fun _ _ => Set.mem_univ _) h_bdy_eq
  have hz := h_all (Set.mem_univ (spacetimeFlatCLE_C n z))
  dsimp [tubeForwardFlat, tubeBackwardRevFlat] at hz
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hz

lemma entire_vector_bhw_diff_analytic (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (n : ℕ) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    AnalyticAt ℂ (vector_bhw_diff R W E n z α) 0 := by
  have h1 : AnalyticAt ℂ (fun x => E.H n α (local_chart x • z)) 0 :=
    local_chart_analytic n (E.H n α) z (h_entire n α z)
  have h2 : AnalyticAt ℂ (fun x => ∑ β : Fin n → ι,
      (∏ i, R.σ (sl2c_chart_invFun (local_chart_e x).1,
        sl2c_chart_invFun (local_chart_e x).2) (α i) (β i)) * E.H n β z) 0 := by
    apply fintype_sum_analyticAt
    intro β
    apply AnalyticAt.mul
    · apply fintype_prod_analyticAt
      intro i
      exact rep_sigma_analytic R (α i) (β i)
    · exact analyticAt_const
  exact AnalyticAt.sub h1 h2

lemma entire_sum_prod_S_eq_H (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    E.H n α z = ∑ β : Fin n → ι, (∏ i, R.σ (-1, -1) (α i) (β i)) * E.H n β z := by
  have hlhs : AnalyticOnNhd ℂ (E.H n α) Set.univ := fun w _ => h_entire n α w
  have hrhs : AnalyticOnNhd ℂ
      (fun w => ∑ β : Fin n → ι, (∏ i, R.σ (-1, -1) (α i) (β i)) * E.H n β w) Set.univ :=
    fun w _ => fintype_sum_analyticAt _ w (fun β => analyticAt_const.mul (h_entire n β w))
  let z₀ := tubeBasePoint n
  have hz₀ : z₀ ∈ forward_tube_n n := tubeBasePoint_mem_forward_tube_n n
  have h_ev : E.H n α =ᶠ[𝓝 z₀]
      fun w => ∑ β : Fin n → ι, (∏ i, R.σ (-1, -1) (α i) (β i)) * E.H n β w := by
    filter_upwards [(forward_tube_n_isOpen n).mem_nhds hz₀] with w hw
    exact sum_prod_S_eq_H R W E h_cov n w hw α
  exact hlhs.eqOn_of_preconnected_of_eventuallyEq hrhs isPreconnected_univ
    (Set.mem_univ z₀) h_ev (Set.mem_univ z)

lemma entire_G_eq_G_neg (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) (A B : SL2C) :
    ∑ β : Fin n → ι, (∏ i, R.σ (-A, -B) (α i) (β i)) * E.H n β z =
      ∑ β : Fin n → ι, (∏ i, R.σ (A, B) (α i) (β i)) * E.H n β z := by
  have hlhs : AnalyticOnNhd ℂ
      (fun w => ∑ β : Fin n → ι, (∏ i, R.σ (-A, -B) (α i) (β i)) * E.H n β w) Set.univ :=
    fun w _ => fintype_sum_analyticAt _ w (fun β => analyticAt_const.mul (h_entire n β w))
  have hrhs : AnalyticOnNhd ℂ
      (fun w => ∑ β : Fin n → ι, (∏ i, R.σ (A, B) (α i) (β i)) * E.H n β w) Set.univ :=
    fun w _ => fintype_sum_analyticAt _ w (fun β => analyticAt_const.mul (h_entire n β w))
  let z₀ := tubeBasePoint n
  have hz₀ : z₀ ∈ forward_tube_n n := tubeBasePoint_mem_forward_tube_n n
  have h_ev : (fun w => ∑ β : Fin n → ι, (∏ i, R.σ (-A, -B) (α i) (β i)) * E.H n β w) =ᶠ[𝓝 z₀]
      (fun w => ∑ β : Fin n → ι, (∏ i, R.σ (A, B) (α i) (β i)) * E.H n β w) := by
    filter_upwards [(forward_tube_n_isOpen n).mem_nhds hz₀] with w hw
    exact G_eq_G_neg R W E h_cov n w hw α A B
  exact hlhs.eqOn_of_preconnected_of_eventuallyEq hrhs isPreconnected_univ
    (Set.mem_univ z₀) h_ev (Set.mem_univ z)

lemma entire_dd_eq_of_phi_eq (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (g g' : SL2C × SL2C) (h : spinorPhi g = spinorPhi g') (α : Fin n → ι) :
    dd R W E n z g' α = dd R W E n z g α := by
  have hk : spinorPhi (g⁻¹ * g') = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hg' : g' = g * (g⁻¹ * g') := by simp
  rcases spinorPhi_eq_one_imp (g⁻¹ * g').1 (g⁻¹ * g').2 hk with h1 | h1
  · have h_id : g⁻¹ * g' = 1 := h1
    rw [h_id, mul_one] at hg'
    rw [← hg']
  · have h2 : g⁻¹ * g' = (-1, -1) := h1
    rw [h2] at hg'
    have h3 : g' = (-g.1, -g.2) := by
      rw [hg']
      refine Prod.ext ?_ ?_ <;> simp
    rw [h3]
    obtain ⟨A, B⟩ := g
    unfold dd Tm
    rw [Geometry.PolarDecomposition.spinorPhi_neg_neg A B,
        entire_G_eq_G_neg R W E h_entire h_cov n z α A B]

lemma entire_vector_bhw_diff_eq_zero_near_zero (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    ∀ᶠ x in 𝓝 (0 : Fin 6 → ℂ), vector_bhw_diff R W E n z α x = 0 := by
  let z₀ := tubeBasePoint n
  have hz₀ : z₀ ∈ forward_tube_n n := tubeBasePoint_mem_forward_tube_n n
  let my_ofReal6 : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℂ) :=
    ContinuousLinearMap.pi (fun i =>
      ContinuousLinearMap.comp Complex.ofRealCLM (ContinuousLinearMap.proj i))
  have h_cont_R : ContinuousAt
      (fun x : Fin 6 → ℝ => local_chart (fun i => (x i : ℂ)) • z₀) 0 := by
    have h_comp : (fun x : Fin 6 → ℝ => local_chart (fun i => (x i : ℂ)) • z₀) =
        (fun x => local_chart x • z₀) ∘ my_ofReal6 := rfl
    rw [h_comp]
    apply ContinuousAt.comp
    · exact local_chart_action_continuous n z₀
    · exact my_ofReal6.continuous.continuousAt
  have h_tube_nhds :
      ∀ᶠ x : Fin 6 → ℝ in 𝓝 0, local_chart (fun i => (x i : ℂ)) • z₀ ∈ forward_tube_n n := by
    have h0 : (fun x : Fin 6 → ℝ => local_chart (fun i => (x i : ℂ)) • z₀) 0 = z₀ := by
      have hz_zero : (fun i => ((0 : Fin 6 → ℝ) i : ℂ)) = 0 := by ext i; simp
      dsimp only
      rw [hz_zero, local_chart_zero]
      exact one_smul _ z₀
    have hz_nhds : forward_tube_n n ∈
        𝓝 ((fun x : Fin 6 → ℝ => local_chart (fun i => (x i : ℂ)) • z₀) 0) := by
      rw [h0]
      exact (forward_tube_n_isOpen n).mem_nhds hz₀
    exact h_cont_R.preimage_mem_nhds hz_nhds
  have h_real_ev :
      ∀ᶠ x : Fin 6 → ℝ in 𝓝 0, vector_bhw_diff R W E n z α (fun i => (x i : ℂ)) = 0 := by
    filter_upwards [h_tube_nhds] with x hx
    let x_c : Fin 6 → ℂ := fun i => (x i : ℂ)
    let Λ := local_chart x_c
    let smulCLM : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => Λ • w
          map_add' := fun u v => by
            ext i μ
            change (Λ.val.val.mulVec (u i + v i)) μ =
              (Λ.val.val.mulVec (u i)) μ + (Λ.val.val.mulVec (v i)) μ
            rw [Matrix.mulVec_add, Pi.add_apply]
          map_smul' := fun c u => by
            ext i μ
            change (Λ.val.val.mulVec (c • u i)) μ = c * (Λ.val.val.mulVec (u i)) μ
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
    have hFx_an : AnalyticOnNhd ℂ (fun w => vector_bhw_diff R W E n w α x_c) Set.univ := by
      intro w _
      have h1 : AnalyticAt ℂ (fun u => E.H n α (smulCLM u)) w :=
        (h_entire n α (smulCLM w)).comp (smulCLM.analyticAt w)
      have h2 : AnalyticAt ℂ (fun u => ∑ β : Fin n → ι,
          (∏ i, R.σ (sl2c_chart_invFun (local_chart_e x_c).1,
            sl2c_chart_invFun (local_chart_e x_c).2) (α i) (β i)) * E.H n β u) w :=
        fintype_sum_analyticAt _ w (fun β => analyticAt_const.mul (h_entire n β w))
      exact h1.sub h2
    have hFx_ev : (fun w => vector_bhw_diff R W E n w α x_c) =ᶠ[𝓝 z₀] 0 := by
      have h_open_pre : IsOpen (smulCLM ⁻¹' forward_tube_n n) :=
        (forward_tube_n_isOpen n).preimage smulCLM.continuous
      have h_mem_nhds : (forward_tube_n n ∩ smulCLM ⁻¹' forward_tube_n n) ∈ 𝓝 z₀ :=
        Filter.inter_mem ((forward_tube_n_isOpen n).mem_nhds hz₀) (h_open_pre.mem_nhds hx)
      filter_upwards [h_mem_nhds] with w ⟨hw1, hw2⟩
      exact vector_bhw_diff_eq_zero_on_real R W E h_cov n w hw1 α x hw2
    exact hFx_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ z₀) hFx_ev (Set.mem_univ z)
  rcases Metric.eventually_nhds_iff_ball.mp h_real_ev with ⟨r₁, hr₁_pos, hr₁⟩
  rcases Metric.eventually_nhds_iff_ball.mp
    (entire_vector_bhw_diff_analytic R W E h_entire n z α).eventually_analyticAt
    with ⟨r₂, hr₂_pos, hr₂⟩
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have h_an_ball : AnalyticOnNhd ℂ (vector_bhw_diff R W E n z α) (Metric.ball 0 r) :=
    fun w hw => hr₂ w (Metric.ball_subset_ball (min_le_right r₁ r₂) hw)
  have h_zero_ball : EqOn (vector_bhw_diff R W E n z α) 0 (Metric.ball 0 r) :=
    Distribution.analyticOnNhd_eqOn_zero_of_real_open
      Metric.isOpen_ball (convex_ball (0 : Fin 6 → ℂ) r).isPreconnected h_an_ball
      (U := Metric.ball (0 : Fin 6 → ℝ) r) Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr_pos⟩
      (fun x hx => by
        rw [Metric.mem_ball, dist_zero_right] at hx ⊢
        have h_norm : ‖(fun i : Fin 6 => (x i : ℂ))‖ = ‖x‖ := by
          apply le_antisymm
          · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun i => ?_)
            simpa using norm_le_pi_norm x i
          · refine (pi_norm_le_iff_of_nonneg
              (norm_nonneg (fun i : Fin 6 => (x i : ℂ)))).mpr (fun i => ?_)
            simpa using norm_le_pi_norm (fun j : Fin 6 => (x j : ℂ)) i
        rwa [h_norm])
      (fun x hx => hr₁ x (Metric.ball_subset_ball (min_le_left r₁ r₂) hx))
  filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with w hw
  exact h_zero_ball hw

lemma entire_local_nbhd (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (h_cov : TubeCovariant R E) (n : ℕ) (z : Fin n → Fin 4 → ℂ) (g1 : SL2C × SL2C) :
    ∀ᶠ Λ in 𝓝 (spinorPhi g1), ∃ x : Fin 6 → ℂ, Λ = spinorPhi (gcart x * g1) ∧
      ∀ α, vector_bhw_diff R W E n (spinorPhi g1 • z) α x = 0 := by
  have h_ev : ∀ᶠ x in 𝓝 (0 : Fin 6 → ℂ), ∀ α : Fin n → ι,
      vector_bhw_diff R W E n (spinorPhi g1 • z) α x = 0 :=
    Filter.eventually_all.mpr (fun α =>
      entire_vector_bhw_diff_eq_zero_near_zero R W E h_entire h_cov n (spinorPhi g1 • z) α)
  obtain ⟨U, hU, hUeq⟩ := eventually_iff_exists_mem.mp h_ev
  have h_img := local_chart_isOpenMap_at_zero U hU
  have h_mult : Tendsto (fun Λ : SpecialSpecialComplexLorentzGroup => Λ * (spinorPhi g1)⁻¹)
      (𝓝 (spinorPhi g1)) (𝓝 1) := by
    have h0 := (continuous_mul_const (spinorPhi g1)⁻¹ : Continuous
      (fun Λ : SpecialSpecialComplexLorentzGroup => Λ * (spinorPhi g1)⁻¹)).tendsto (spinorPhi g1)
    rwa [mul_inv_cancel] at h0
  filter_upwards [h_mult h_img] with Λ hΛ
  obtain ⟨x, hx, hxe⟩ := hΛ
  refine ⟨x, ?_, hUeq x hx⟩
  rw [map_mul, ← local_chart_eq, hxe, inv_mul_cancel_right]

theorem entire_complexCovariant_all (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (h_cov : TubeCovariant R E)
    (n : ℕ) (A B : SL2C) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    E.H n α (spinorPhi (A, B) • z) =
      ∑ β : Fin n → ι, (∏ i, R.σ (A, B) (α i) (β i)) * E.H n β z := by
  let D := orbit_domain 0 0
  have hD_conn : IsConnected D := is_connected_orbit_domain 0 0 forward_tube_zero_mem
  have hD_open : IsOpen D := orbit_domain_isOpen 0 0
  let u : Set SpecialSpecialComplexLorentzGroup :=
    {Λ | Λ ∈ D ∧ ∃ g, spinorPhi g = Λ ∧ ∀ α', dd R W E n z g α' = 0}
  let v : Set SpecialSpecialComplexLorentzGroup := D \ u
  have hu_open : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro Λ0 ⟨hΛ0D, g0, hg0, hd0⟩
    subst hg0
    have h_loc := entire_local_nbhd R W E h_entire h_cov n z g0
    have h_D : D ∈ 𝓝 (spinorPhi g0) := hD_open.mem_nhds hΛ0D
    filter_upwards [h_loc, h_D] with Λ ⟨x, hΛx, hx0⟩ hD
    refine ⟨hD, gcart x * g0, hΛx.symm, ?_⟩
    intro α'
    rw [dd_mul]
    have h1 : E.H n α' (spinorPhi (gcart x) • (spinorPhi g0 • z)) -
        ∑ β, Tm R n (gcart x) α' β * E.H n β (spinorPhi g0 • z) =
        vector_bhw_diff R W E n (spinorPhi g0 • z) α' x := rfl
    rw [h1, hx0 α']
    simp [hd0]
  have hv_open : IsOpen v := by
    rw [isOpen_iff_mem_nhds]
    rintro Λ1 ⟨hΛ1D, hΛ1u⟩
    obtain ⟨g1, hg1⟩ := spinorPhi_surjective Λ1
    subst hg1
    have h_loc := entire_local_nbhd R W E h_entire h_cov n z g1
    have h_D : D ∈ 𝓝 (spinorPhi g1) := hD_open.mem_nhds hΛ1D
    filter_upwards [h_loc, h_D] with Λ ⟨x, hΛx, hx0⟩ hD
    refine ⟨hD, ?_⟩
    rintro ⟨_, g', hg', hd'⟩
    apply hΛ1u
    refine ⟨hΛ1D, g1, rfl, ?_⟩
    have hphi : spinorPhi (gcart x * g1) = spinorPhi g' := by rw [← hΛx, hg']
    have hzero : ∀ α', dd R W E n z (gcart x * g1) α' = 0 := by
      intro α'
      rw [entire_dd_eq_of_phi_eq R W E h_entire h_cov n z _ _ hphi.symm α']
      exact hd' α'
    have hzero' : ∀ α', ∑ β, Tm R n (gcart x) α' β * dd R W E n z g1 β = 0 := by
      intro α'
      have h_mul := hzero α'
      rw [dd_mul] at h_mul
      have h1 : E.H n α' (spinorPhi (gcart x) • (spinorPhi g1 • z)) -
          ∑ β, Tm R n (gcart x) α' β * E.H n β (spinorPhi g1 • z) =
          vector_bhw_diff R W E n (spinorPhi g1 • z) α' x := rfl
      rw [h1, hx0 α', zero_add] at h_mul
      exact h_mul
    exact Tm_injective R n (gcart x) _ hzero'
  have huv : Disjoint u v := by
    rw [Set.disjoint_iff]
    rintro Λ ⟨hu, hv⟩
    exact hv.2 hu
  have h_union : D ⊆ u ∪ v := by
    intro Λ hΛ
    by_cases h : Λ ∈ u
    · exact Or.inl h
    · exact Or.inr ⟨hΛ, h⟩
  have h_nonempty : (D ∩ u).Nonempty := by
    have h1 : (1 : SpecialSpecialComplexLorentzGroup) ∈ D := mem_orbit_domain_zero 1
    refine ⟨1, h1, h1, 1, map_one _, ?_⟩
    intro α'
    unfold dd
    have e : (1 : SpecialSpecialComplexLorentzGroup) • z = z := one_smul _ z
    rw [map_one, e]
    simp [Tm_one]
  have h_sub : D ⊆ u :=
    hD_conn.isPreconnected.subset_left_of_subset_union hu_open hv_open huv h_union h_nonempty
  have hmem : spinorPhi (A, B) ∈ u := h_sub (mem_orbit_domain_zero (spinorPhi (A, B)))
  obtain ⟨_, g, hg, hd⟩ := hmem
  have h_dd := entire_dd_eq_of_phi_eq R W E h_entire h_cov n z g (A, B) hg α
  rw [hd α] at h_dd
  unfold dd Tm at h_dd
  exact sub_eq_zero.mp h_dd

lemma entire_H_neg_eq_sum_sigma_pt (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    (E : TubeExtension W)
    (h_entire : ∀ (m : ℕ) (β : Fin m → ι) (w : Fin m → Fin 4 → ℂ), AnalyticAt ℂ (E.H m β) w)
    (h_cov : TubeCovariant R E)
    (n : ℕ) (z : Fin n → Fin 4 → ℂ) (α : Fin n → ι) :
    E.H n α (-z) = ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * E.H n β z := by
  have h := entire_complexCovariant_all R W E h_entire h_cov n (-1) 1 z α
  rwa [spinorPhi_neg_one_one_smul] at h


end QFT
