import Conjectures.Mohar.General.UpperAndSquare
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.LinearAlgebra.Matrix.ToLin

open Matrix Unitary
open scoped BigOperators

namespace MoharGeneral

def IsProjectivePlaneIncidenceMatrix (q : ℕ)
    (N : Matrix (Fin (q ^ 2 + q + 1)) (Fin (q ^ 2 + q + 1)) ℤ) : Prop :=
  (∀ i j, N i j = 0 ∨ N i j = 1) ∧
    N * Nᵀ = (q : ℤ) • (1 : Matrix _ _ ℤ) + Matrix.of (fun _ _ => 1)

def HasProjectivePlane (q : ℕ) : Prop :=
  ∃ N, IsProjectivePlaneIncidenceMatrix q N

-- Each chosen sign makes the first equation solvable for the first coordinate.
-- Substitution leaves the last coordinate available for the induction.
private theorem signed_elimination (n : ℕ)
    (L : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin n → ℚ)) :
    ∃ z, z (Fin.last n) = 1 ∧ ∀ i, (L z i) ^ 2 = (z i.castSucc) ^ 2 := by
  induction n with
  | zero =>
    exact ⟨fun _ => 1, rfl, fun i => i.elim0⟩
  | succ n ih =>
    let e : Fin (n + 2) → ℚ := Fin.cons 1 0
    let a := L e 0
    obtain ⟨s, hs, hsa⟩ : ∃ s : ℚ, s ^ 2 = 1 ∧ s - a ≠ 0 := by
      by_cases h : a = 1
      · exact ⟨-1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨1, by norm_num, sub_ne_zero.mpr (Ne.symm h)⟩
    let head (t : Fin (n + 1) → ℚ) : ℚ := L (Fin.cons 0 t) 0 / (s - a)
    let lift : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin (n + 2) → ℚ) :=
      { toFun := fun t => Fin.cons (head t) t
        map_add' := fun t u => by
          have he : Fin.cons (0 : ℚ) (t + u) = Fin.cons (α := fun _ => ℚ) 0 t + Fin.cons (α := fun _ => ℚ) 0 u := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [head, he, add_div]
          · simp
        map_smul' := fun c t => by
          have he : Fin.cons (0 : ℚ) (c • t) = c • Fin.cons (α := fun _ => ℚ) 0 t := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [head, he, mul_div_assoc]
          · simp }
    let tail : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
      { toFun := fun t i => L (lift t) i.succ
        map_add' := fun t u => by funext i; simp
        map_smul' := fun c t => by funext i; simp }
    obtain ⟨t, ht, htail⟩ := ih tail
    refine ⟨lift t, ?_, ?_⟩
    · change Fin.cons (α := fun _ => ℚ) (head t) t (Fin.last n).succ = 1
      simpa using ht
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have he : lift t = head t • e + Fin.cons (α := fun _ => ℚ) 0 t := by
          funext j
          refine Fin.cases ?_ (fun k => ?_) j <;> simp [lift, e]
        have hhead : head t * (s - a) = L (Fin.cons 0 t) 0 :=
          div_mul_cancel₀ _ hsa
        have hh : L (lift t) 0 = s * head t := by
          rw [he, map_add, map_smul]
          change head t * a + L (Fin.cons 0 t) 0 = _
          linear_combination -hhead
        change (L (lift t) 0) ^ 2 = (head t) ^ 2
        rw [hh, mul_pow, hs, one_mul]
      · exact htail j

-- The transpose of the Euler four-square matrix for (2, 1, 1, 0), divided by six.
private def fourSquareInverse (z : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![(2 * z 0 - z 1 - z 2) / 6, (z 0 + 2 * z 1 - z 3) / 6,
    (z 0 + 2 * z 2 + z 3) / 6, (z 1 - z 2 + 2 * z 3) / 6]

private theorem fourSquareInverse_norm (z : Fin 4 → ℚ) :
    (∑ i, z i ^ 2) = 6 * ∑ i, fourSquareInverse z i ^ 2 := by
  simp [Fin.sum_univ_four, fourSquareInverse, Fin.isValue]
  ring

private def blockInverse : (Fin 44 → ℚ) →ₗ[ℚ] (Fin 44 → ℚ) where
  toFun z i :=
    let p := (finProdFinEquiv (m := 11) (n := 4)).symm i
    fourSquareInverse (fun j => z (finProdFinEquiv (p.1, j))) p.2
  map_add' z w := by
    funext i
    simp only [Pi.add_apply]
    generalize (finProdFinEquiv (m := 11) (n := 4)).symm i = p
    generalize p.2 = j
    fin_cases j <;> simp [fourSquareInverse] <;> ring
  map_smul' c z := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    generalize (finProdFinEquiv (m := 11) (n := 4)).symm i = p
    generalize p.2 = j
    fin_cases j <;> simp [fourSquareInverse] <;> ring

private theorem blockInverse_norm (z : Fin 44 → ℚ) :
    (∑ i, z i ^ 2) = 6 * ∑ i, blockInverse z i ^ 2 := by
  let e := finProdFinEquiv (m := 11) (n := 4)
  rw [← e.sum_comp (fun i => z i ^ 2), ← e.sum_comp (fun i => blockInverse z i ^ 2)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin 4) : blockInverse z (e (i, j)) =
      fourSquareInverse (fun k => z (e (i, k))) j := by
    change fourSquareInverse (fun k => z (e ((e.symm (e (i, j))).1, k)))
      ((e.symm (e (i, j))).2) = _
    simp
  simp_rw [h]
  exact fourSquareInverse_norm _

private theorem three_dvd_of_sq_add_sq {b c : ℤ} (h : (3 : ℤ) ∣ b ^ 2 + c ^ 2) :
    (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c := by
  have hmod (z : ℤ) : (z : ZMod 3) = 0 ↔ (3 : ℤ) ∣ z := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  have hh : (b : ZMod 3) ^ 2 + (c : ZMod 3) ^ 2 = 0 := by
    exact_mod_cast (hmod _).2 h
  have check : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  exact ⟨(hmod _).mp (check _ _ hh).1, (hmod _).mp (check _ _ hh).2⟩

private theorem no_six_integer (a b c : ℤ) (ha : a ≠ 0)
    (h : 6 * a ^ 2 = b ^ 2 + c ^ 2) : False := by
  obtain ⟨⟨b', hb⟩, ⟨c', hc⟩⟩ := three_dvd_of_sq_add_sq (b := b) (c := c)
    (h ▸ (show (3 : ℤ) ∣ 6 * a ^ 2 from ⟨2 * a ^ 2, by ring⟩))
  have hs : 2 * a ^ 2 = 3 * (b' ^ 2 + c' ^ 2) := by
    rw [hb, hc] at h
    nlinarith only [h]
  have hd : (3 : ℤ) ∣ a ^ 2 := by
    refine ⟨a ^ 2 - (b' ^ 2 + c' ^ 2), ?_⟩
    linear_combination -hs
  obtain ⟨a'', ha''⟩ := (three_dvd_of_sq_add_sq (c := 0) (by simpa using hd)).1
  have hn : a'' ≠ 0 := by
    intro hz
    apply ha
    simp [ha'', hz]
  have he : 6 * a'' ^ 2 = b' ^ 2 + c' ^ 2 := by
    rw [ha''] at hs
    nlinarith only [hs]
  exact no_six_integer a'' b' c' hn he
termination_by a.natAbs
decreasing_by
  rw [ha'', Int.natAbs_mul]
  have := Int.natAbs_pos.mpr hn
  norm_num
  omega

private theorem no_six_rational (a b : ℚ) (h : 6 * a ^ 2 = b ^ 2 + 1) : False := by
  let A : ℤ := a.num * b.den
  let B : ℤ := b.num * a.den
  let C : ℤ := (a.den : ℤ) * b.den
  have ha : a ≠ 0 := by
    intro hz
    rw [hz] at h
    nlinarith
  have hA : A ≠ 0 := by
    have hn : a.num ≠ 0 := by
      intro hz
      apply ha
      rw [← a.num_div_den, hz]
      simp
    exact mul_ne_zero hn (by exact_mod_cast b.den_ne_zero)
  apply no_six_integer A B C hA
  have he : (6 : ℚ) * (A : ℚ) ^ 2 = (B : ℚ) ^ 2 + (C : ℚ) ^ 2 := by
    have hA' : (A : ℚ) = a * (C : ℚ) := by
      rw [← a.num_div_den]
      push_cast [A, C]
      field_simp [a.den_ne_zero]
    have hB' : (B : ℚ) = b * (C : ℚ) := by
      rw [← b.num_div_den]
      push_cast [B, C]
      field_simp [b.den_ne_zero]
    rw [hA', hB']
    linear_combination (C : ℚ) ^ 2 * h
  exact_mod_cast he

/-- The order-six Bruck–Ryser obstruction over the rationals. -/
theorem bruck_ryser_order_six (N : Matrix (Fin 43) (Fin 43) ℚ) :
    N * Nᵀ ≠ (6 : ℚ) • (1 : Matrix _ _ ℚ) + Matrix.of (fun _ _ => 1) := by
  intro hN
  let truncate : (Fin 44 → ℚ) →ₗ[ℚ] (Fin 43 → ℚ) :=
    { toFun := fun x i => x i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := Nᵀ.mulVecLin.comp (truncate.comp blockInverse)
  obtain ⟨z, hz, hy⟩ := signed_elimination 43 L
  let x := blockInverse z
  let u : Fin 43 → ℚ := truncate x
  let y := Nᵀ *ᵥ u
  have hy' (i : Fin 43) : y i ^ 2 = z i.castSucc ^ 2 := hy i
  have hnorm : (∑ i, y i ^ 2) = 6 * (∑ i, u i ^ 2) + (∑ i, u i) ^ 2 := by
    have H : y ⬝ᵥ y = u ⬝ᵥ ((N * Nᵀ) *ᵥ u) := by
      rw [← mulVec_mulVec]
      exact dotProduct_transpose_mulVec N y u
    have hJ : (Matrix.of (fun _ _ => (1 : ℚ)) *ᵥ u) = fun _ : Fin 43 => ∑ i, u i := by
      funext i
      simp [mulVec, dotProduct]
    rw [hN, add_mulVec, smul_mulVec, one_mulVec, hJ, dotProduct_add, dotProduct_smul] at H
    simpa only [dotProduct, sq, smul_eq_mul, Finset.sum_mul] using H
  have hblock := blockInverse_norm z
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i => blockInverse z i ^ 2), hz] at hblock
  change (∑ i : Fin 43, z i.castSucc ^ 2) + 1 ^ 2 =
    6 * ((∑ i : Fin 43, u i ^ 2) + x (Fin.last 43) ^ 2) at hblock
  simp_rw [hy'] at hnorm
  exact no_six_rational (x (Fin.last 43)) (∑ i, u i) (by linarith)

theorem not_hasProjectivePlane_six : ¬ HasProjectivePlane 6 := by
  rintro ⟨N, -, hN⟩
  apply bruck_ryser_order_six (N.map (Int.castRingHom ℚ))
  have h := congrArg (fun M : Matrix (Fin 43) (Fin 43) ℤ => M.map (Int.castRingHom ℚ)) hN
  change (N * Nᵀ).map (Int.castRingHom ℚ) = _ at h
  rw [Matrix.map_mul, Matrix.transpose_map] at h
  rw [h]
  ext i j
  change (((6 : ℤ) • (1 : Matrix (Fin 43) (Fin 43) ℤ) +
    Matrix.of (fun _ _ => 1) : Matrix (Fin 43) (Fin 43) ℤ) i j : ℚ) =
    ((6 : ℚ) • (1 : Matrix (Fin 43) (Fin 43) ℚ) + Matrix.of (fun _ _ => 1) : Matrix (Fin 43) (Fin 43) ℚ) i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply]
  split <;> norm_num


/-- Upper bound for the number of vertices within three steps of one vertex. -/
def projectivePlaneBallBound (d : ℕ) : ℕ :=
  1 + d + d * (d - 1) + d * (d - 1) ^ 2

noncomputable def projectivePlaneGapPolynomial (d x : ℝ) : ℝ :=
  (x ^ 2 - (d - 1)) * (x ^ 2 - d ^ 2)

noncomputable def projectivePlaneGap (d : ℕ) : ℝ :=
  1 / ((projectivePlaneBallBound d : ℝ) * (4 * (d : ℝ) ^ 4) * (48 * (d : ℝ) ^ 3))

section Graph

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def defectMatrix (d : ℕ) : Matrix V V ℤ :=
  (G.adjMatrix ℤ ^ 2 - ((d : ℤ) - 1) • 1) * (G.adjMatrix ℤ ^ 2 - (d : ℤ) ^ 2 • 1)

private theorem defectMatrix_expand (d : ℕ) :
    defectMatrix G d = G.adjMatrix ℤ ^ 4 -
      (((d : ℤ) - 1) + (d : ℤ) ^ 2) • G.adjMatrix ℤ ^ 2 +
      (((d : ℤ) - 1) * (d : ℤ) ^ 2) • 1 := by
  simp only [defectMatrix, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, add_smul]
  rw [← pow_add (G.adjMatrix ℤ) 2 2, mul_comm ((d : ℤ) ^ 2)]
  norm_num
  abel

private theorem adj_pow_nonneg (k : ℕ) (u v : V) : 0 ≤ (G.adjMatrix ℤ ^ k) u v := by
  rw [G.adjMatrix_pow_apply_eq_card_walk]
  positivity

private theorem adj_pow_component (k : ℕ) {u v : V}
    (h : G.connectedComponentMk u ≠ G.connectedComponentMk v) :
    (G.adjMatrix ℤ ^ k) u v = 0 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk]
  rw [SimpleGraph.card_set_walk_length_eq]
  have hz : G.finsetWalkLength k u v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun p _ => h (SimpleGraph.ConnectedComponent.sound p.reachable))
  simp [hz]

omit [DecidableEq V] in
private theorem degree_induce_of_closed (s : Set V)
    (hclosed : ∀ {u v : V}, u ∈ s → G.Adj u v → v ∈ s) (u : s) :
    (G.induce s).degree u = G.degree u.val := by
  let e : (G.induce s).neighborSet u ≃ G.neighborSet u.val :=
    { toFun := fun v => ⟨v.val.val, v.property⟩
      invFun := fun v => ⟨⟨v.val, hclosed u.property v.property⟩, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using Fintype.card_congr e

private theorem adj_pow_induce_of_closed (s : Set V)
    (hclosed : ∀ {u v : V}, u ∈ s → G.Adj u v → v ∈ s) (k : ℕ) (u v : s) :
    ((G.induce s).adjMatrix ℤ ^ k) u v = (G.adjMatrix ℤ ^ k) u.val v.val := by
  induction k generalizing u v with
  | zero =>
    simp [Matrix.one_apply, Subtype.ext_iff]
  | succ k ih =>
    simp only [pow_succ', SimpleGraph.adjMatrix_mul_apply]
    let e : ((G.induce s).neighborSet u) ≃ G.neighborSet u.val :=
      { toFun := fun w => ⟨w.val.val, w.property⟩
        invFun := fun w => ⟨⟨w.val, hclosed u.property w.property⟩, w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Finset.sum_subtype ((G.induce s).neighborFinset u)
      (fun w => (G.induce s).mem_neighborFinset u w)
      (fun w => ((G.induce s).adjMatrix ℤ ^ k) w v),
      Finset.sum_subtype (G.neighborFinset u.val) (fun w => G.mem_neighborFinset u.val w)
      (fun w => (G.adjMatrix ℤ ^ k) w v.val)]
    refine Fintype.sum_equiv e _ _ (fun w => ?_)
    simpa only [e, Equiv.coe_fn_mk] using ih w.val v

private theorem defectMatrix_induce_of_closed (s : Set V)
    (hclosed : ∀ {u v : V}, u ∈ s → G.Adj u v → v ∈ s) (d : ℕ) (u v : s) :
    defectMatrix (G.induce s) d u v = defectMatrix G d u.val v.val := by
  simp only [defectMatrix_expand, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    adj_pow_induce_of_closed G s hclosed, Matrix.one_apply, Subtype.ext_iff]

private theorem defectMatrix_other_component (d : ℕ) {u v : V}
    (h : G.connectedComponentMk u ≠ G.connectedComponentMk v) :
    defectMatrix G d u v = 0 := by
  have huv : u ≠ v := fun e => h (congrArg G.connectedComponentMk e)
  simp only [defectMatrix_expand, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    adj_pow_component G _ h, Matrix.one_apply, ite_eq_right huv, smul_zero, sub_zero, add_zero]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem distance_prefix (hconn : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (k : ℕ) (hk : k ≤ p.length) :
    G.dist u (p.getVert k) = k := by
  have h₁ := G.dist_le (p.take k)
  have h₂ := G.dist_le (p.drop k)
  have h₃ : G.dist u v ≤ G.dist u (p.getVert k) + G.dist (p.getVert k) v :=
    hconn.dist_triangle
  rw [p.take_length, min_eq_left hk] at h₁
  rw [p.drop_length] at h₂
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem distance_parent (hconn : G.Connected) (u v : V) (k : ℕ)
    (hk : G.dist u v = k + 1) : ∃ w, G.dist u w = k ∧ G.Adj w v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  have hlen : k + 1 = p.length := hk.symm.trans hp.symm
  refine ⟨p.getVert k, distance_prefix G hconn p hp k (by omega), ?_⟩
  have he := p.adj_getVert_succ (i := k) (by omega : k < p.length)
  rwa [hlen, p.getVert_length] at he

private theorem distance_layer_bound (hconn : G.Connected) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (u : V) (k : ℕ) :
    (Finset.univ.filter (fun v => G.dist u v = k + 2)).card ≤
      (Finset.univ.filter (fun v => G.dist u v = k + 1)).card * (d - 1) := by
  let t := Finset.univ.filter (fun v => G.dist u v = k + 1)
  let S (w : V) := (G.neighborFinset w).filter (fun v => G.dist u v = k + 2)
  have hcover : Finset.univ.filter (fun v => G.dist u v = k + 2) ⊆ t.biUnion S := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    obtain ⟨w, hw, hwv⟩ := distance_parent G hconn u v (k + 1) hv'
    exact Finset.mem_biUnion.mpr ⟨w, by simp [t, hw], by simp [S, hwv, hv']⟩
  have hS (w : V) (hw : w ∈ t) : (S w).card ≤ d - 1 := by
    have hw' := (Finset.mem_filter.mp hw).2
    obtain ⟨v, hv, hvw⟩ := distance_parent G hconn u w k hw'
    have hsub : S w ⊆ (G.neighborFinset w).erase v := by
      intro j hj
      obtain ⟨hj', hdist⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_erase.mpr ⟨fun he => by rw [he, hv] at hdist; omega, hj'⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w v).mpr hvw.symm),
      SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hdeg w) _
  calc
    _ ≤ (t.biUnion S).card := Finset.card_le_card hcover
    _ ≤ ∑ w ∈ t, (S w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ t, (d - 1) := Finset.sum_le_sum hS
    _ = _ := by simp [t]

private theorem card_le_ball_bound (hconn : G.Connected) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (u : V) (hu : ∀ v, G.dist u v ≤ 3) :
    Fintype.card V ≤ projectivePlaneBallBound d := by
  let t (k : ℕ) := Finset.univ.filter (fun v => G.dist u v = k)
  have h₀ : (t 0).card = 1 := by
    rw [show t 0 = {u} by ext v; simpa [t] using (hconn.dist_eq_zero_iff (u := u) (v := v)).trans eq_comm]
    simp
  have h₁ : (t 1).card ≤ d := by
    rw [show t 1 = G.neighborFinset u by ext v; simp [t, SimpleGraph.dist_eq_one_iff_adj]]
    simpa using hdeg u
  have h₂ := (distance_layer_bound G hconn hdeg u 0).trans (Nat.mul_le_mul_right (d - 1) h₁)
  have h₃ := (distance_layer_bound G hconn hdeg u 1).trans (Nat.mul_le_mul_right (d - 1) h₂)
  have hcover : (Finset.univ : Finset V) ⊆ (t 0 ∪ t 1) ∪ (t 2 ∪ t 3) := by
    intro v _
    have hv := hu v
    simp only [Finset.mem_union, t, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcount := Finset.card_le_card hcover
  have hpair := Finset.card_union_le (t 0 ∪ t 1) (t 2 ∪ t 3)
  have hp₀ := Finset.card_union_le (t 0) (t 1)
  have hp₂ := Finset.card_union_le (t 2) (t 3)
  change (t 2).card ≤ d * (d - 1) at h₂
  change (t 3).card ≤ d * (d - 1) * (d - 1) at h₃
  rw [Finset.card_univ] at hcount
  unfold projectivePlaneBallBound
  rw [pow_two, ← mul_assoc]
  omega

private theorem defectMatrix_row_nonzero_of_large (hconn : G.Connected) {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d) (hlarge : projectivePlaneBallBound d < Fintype.card V)
    (u : V) : ∃ v, defectMatrix G d u v ≠ 0 := by
  have hex : ∃ v, 3 < G.dist u v := by
    by_contra! h
    exact (not_le_of_gt hlarge) (card_le_ball_bound G hconn hdeg u h)
  obtain ⟨w, hw⟩ := hex
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u w
  let v := p.getVert 4
  have hlen : 4 ≤ p.length := by omega
  have hv : G.dist u v = 4 := distance_prefix G hconn p hp 4 hlen
  have hne : u ≠ v := by
    intro e
    rw [e, SimpleGraph.dist_self] at hv
    omega
  have h₂ : (G.adjMatrix ℤ ^ 2) u v = 0 := by
    rw [G.adjMatrix_pow_apply_eq_card_walk]
    rw [SimpleGraph.card_set_walk_length_eq]
    have hz : G.finsetWalkLength 2 u v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun q hq => by
        have h := G.dist_le q
        rw [hv, SimpleGraph.mem_finsetWalkLength_iff.mp hq] at h
        omega)
    simp [hz]
  have h₄ : 0 < (G.adjMatrix ℤ ^ 4) u v := by
    rw [G.adjMatrix_pow_apply_eq_card_walk]
    rw [SimpleGraph.card_set_walk_length_eq]
    exact_mod_cast Finset.card_pos.mpr
      (show (G.finsetWalkLength 4 u v).Nonempty from
        ⟨p.take 4, SimpleGraph.mem_finsetWalkLength_iff.mpr (by rw [p.take_length, min_eq_left hlen])⟩)
  refine ⟨v, ?_⟩
  simpa only [defectMatrix_expand, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    h₂, Matrix.one_apply, ite_eq_right hne, smul_zero, sub_zero, add_zero] using h₄.ne'


-- The shifted square has integral nonnegative entries. The scaled
-- idempotence equation forces its entries to be the indicator of an equivalence relation.
private theorem regular_defectMatrix_zero [Nonempty V] {d : ℕ}
    (hconn : G.Connected) (hd : 3 ≤ d) (hreg : ∀ v, G.degree v = d)
    (hz : defectMatrix G d = 0) :
    HasProjectivePlane (d - 1) ∧
      (G.IsBipartite ∨
        Fintype.card V = (d - 1) ^ 2 + (d - 1) + 1 ∧
          G.adjMatrix ℤ ^ 2 = ((d : ℤ) - 1) • 1 + Matrix.of (fun _ _ => 1)) := by
  let q : ℕ := d - 1
  let m : ℕ := q ^ 2 + q + 1
  let A := G.adjMatrix ℤ
  let K := A ^ 2 - (q : ℤ) • 1
  have hqd : q + 1 = d := by dsimp [q]; omega
  have hq : (q : ℤ) = (d : ℤ) - 1 := by omega
  have hm : (m : ℤ) = (d : ℤ) ^ 2 - q := by
    push_cast [m]
    nlinarith [hq]
  have hdiag (i : V) : K i i = 1 := by
    simp only [K, A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_left,
      smul_eq_mul, mul_one, pow_two, G.adjMatrix_mul_self_apply_self, hreg, hq]
    ring
  have hoff (i j : V) (hij : i ≠ j) : K i j = (A ^ 2) i j := by
    simp only [K, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right hij,
      smul_zero, sub_zero]
  have hnonneg (i j : V) : 0 ≤ K i j := by
    by_cases he : i = j
    · subst j
      rw [hdiag]
      norm_num
    · rw [hoff i j he]
      exact adj_pow_nonneg G 2 i j
  have hsym (i j : V) : K i j = K j i := by
    have ht : Kᵀ = K := by
      simp only [K, pow_two, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_one, A, G.transpose_adjMatrix]
    exact (congrFun (congrFun ht j) i)
  have hrows (i : V) : ∑ j, K i j = m := by
    have hA (j : V) : ∑ k, A j k = (d : ℤ) := by
      simpa [A, Matrix.mulVec, dotProduct] using
        (G.adjMatrix_mulVec_const_apply_of_regular (α := ℤ) (a := 1) hreg (v := j))
    have hone : (∑ j, (1 : Matrix V V ℤ) i j) = 1 := by simp [Matrix.one_apply]
    have hsum : (∑ j, (A ^ 2) i j) = (d : ℤ) ^ 2 := by
      simp only [pow_two, A, G.adjMatrix_mul_apply]
      rw [Finset.sum_comm]
      simp only [show ∀ j, (∑ k, G.adjMatrix ℤ j k) = (d : ℤ) from hA,
        Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg, nsmul_eq_mul]
    simp only [K, Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib, smul_eq_mul,
      ← Finset.mul_sum, hsum, hone, mul_one, hm]
  have hproj : K * K = (m : ℤ) • K := by
    have he : A ^ 2 - (d : ℤ) ^ 2 • (1 : Matrix V V ℤ) =
        K - (m : ℤ) • 1 := by
      dsimp only [K]
      rw [sub_sub, ← add_smul, hm]
      congr 2
      ring
    change (A ^ 2 - ((d : ℤ) - 1) • 1) * (A ^ 2 - (d : ℤ) ^ 2 • 1) = 0 at hz
    rw [← hq, ← show K = A ^ 2 - (q : ℤ) • 1 from rfl, he, mul_sub,
      Matrix.mul_smul, Matrix.mul_one, sub_eq_zero] at hz
    exact hz
  have hbool (i j : V) : K i j = 0 ∨ K i j = 1 := by
    have hsq : (∑ j, K i j ^ 2) = m := by
      have hh := congrFun (congrFun hproj i) i
      simpa only [Matrix.mul_apply, ← hsym i, ← pow_two, Matrix.smul_apply,
        hdiag, smul_eq_mul, mul_one] using hh
    have hs : ∑ j, (K i j ^ 2 - K i j) = 0 := by
      rw [Finset.sum_sub_distrib, hsq, hrows, sub_self]
    have hn (j : V) : 0 ≤ K i j ^ 2 - K i j := by
      rcases eq_or_lt_of_le (hnonneg i j) with he | hp
      · rw [← he]; norm_num
      · have h₁ : 0 ≤ K i j - 1 := by omega
        nlinarith only [mul_nonneg (hnonneg i j) h₁]
    have hj := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hn k)
      (Finset.mem_univ j)
    rw [hs] at hj
    have he : K i j * (K i j - 1) = 0 := by linarith only [hj, hn j]
    exact (mul_eq_zero.mp he).imp id sub_eq_zero.mp
  have htrans {i j k : V} (hij : K i j = 1) (hjk : K j k = 1) : K i k = 1 := by
    have hle : K i j * K j k ≤ (K * K) i k := by
      rw [Matrix.mul_apply]
      exact Finset.single_le_sum (fun w _ => mul_nonneg (hnonneg i w) (hnonneg w k))
        (Finset.mem_univ j)
    rw [hij, hjk, hproj, Matrix.smul_apply] at hle
    rcases hbool i k with h | h
    · rw [h, smul_zero] at hle
      norm_num at hle
    · exact h
  have htwo {i j k : V} (hij : G.Adj i j) (hjk : G.Adj j k) : K i k = 1 := by
    by_cases he : i = k
    · simpa only [he] using hdiag k
    rcases hbool i k with h | h
    · rw [hoff i k he, pow_two] at h
      change (G.adjMatrix ℤ * G.adjMatrix ℤ) i k = 0 at h
      rw [G.adjMatrix_mul_apply] at h
      have hle := Finset.single_le_sum
        (fun w (_ : w ∈ G.neighborFinset i) => show 0 ≤ G.adjMatrix ℤ w k by
          by_cases hrel : G.Adj w k <;> simp [SimpleGraph.adjMatrix_apply, hrel])
        ((G.mem_neighborFinset i j).mpr hij)
      rw [h, SimpleGraph.adjMatrix_apply, ite_eq_left hjk] at hle
      norm_num at hle
    · exact h
  have htransport {i v w j : V} (hiv : K i v = 1)
      (hvw : G.Adj v w) (hij : G.Adj i j) : K w j = 1 := by
    by_cases he : i = v
    · exact htwo hvw.symm (he ▸ hij)
    rw [hoff i v he, pow_two] at hiv
    change (G.adjMatrix ℤ * G.adjMatrix ℤ) i v = 1 at hiv
    rw [G.adjMatrix_mul_apply] at hiv
    have hex : ∃ u ∈ G.neighborFinset i, G.Adj u v := by
      by_contra! hn
      have hh : ∑ u ∈ G.neighborFinset i, G.adjMatrix ℤ u v = 0 :=
        Finset.sum_eq_zero fun u hu => by simp [SimpleGraph.adjMatrix_apply, hn u hu]
      rw [hh] at hiv
      norm_num at hiv
    obtain ⟨u, hu, huv⟩ := hex
    exact htrans (htwo hvw.symm huv.symm) (htwo ((G.mem_neighborFinset i u).mp hu).symm hij)
  let C (v : V) := {i : V | K v i = 1}
  have hcard (v : V) : Fintype.card (C v) = m := by
    have hb (i : V) : K v i = if K v i = 1 then 1 else 0 := by
      rcases hbool v i with h | h <;> simp [h]
    have hs : (∑ i, if K v i = 1 then (1 : ℤ) else 0) = m :=
      (Finset.sum_congr rfl (fun i _ => (hb i).symm)).trans (hrows v)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    rw [Fintype.card_subtype]
    change (Finset.univ.filter (fun i => K v i = 1)).card = m
    exact_mod_cast hs
  obtain ⟨v⟩ := ‹Nonempty V›
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hvw := (G.mem_neighborFinset v w).mp hw
  have hclosed_all (S : Set V) (hv : v ∈ S)
      (hclosed : ∀ {i j : V}, i ∈ S → G.Adj i j → j ∈ S) (i : V) : i ∈ S := by
    have hw {j k : V} (p : G.Walk j k) : k ∈ S → j ∈ S := by
      induction p with
      | nil => exact id
      | cons ha _ ih => exact fun hk => hclosed (ih hk) ha.symm
    exact hw (hconn.preconnected i v).some hv
  have hvwClass {i j : V} (hi : i ∈ C v) (hij : G.Adj i j) : j ∈ C w :=
    htransport ((hsym i v).trans hi) hvw hij
  have hwvClass {i j : V} (hi : i ∈ C w) (hij : G.Adj i j) : j ∈ C v :=
    htransport ((hsym i w).trans hi) hvw.symm hij
  have hcases : G.IsBipartite ∨ Fintype.card V = m ∧
      A ^ 2 = ((d : ℤ) - 1) • 1 + Matrix.of (fun _ _ => 1) := by
    by_cases he : K v w = 1
    · have hall (i : V) : i ∈ C v := hclosed_all (C v) (hdiag v)
        (fun hi ha => htrans he (hvwClass hi ha)) i
      right
      constructor
      · have e : V ≃ C v :=
          { toFun := fun i => ⟨i, hall i⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact (Fintype.card_congr e).trans (hcard v)
      · have hK : K = Matrix.of (fun _ _ => 1) := by
          ext i j
          exact htrans ((hsym i v).trans (hall i)) (hall j)
        rw [← hK, ← hq]
        dsimp only [K]
        abel
    · have hall (i : V) : i ∈ C v ∪ C w := hclosed_all (C v ∪ C w) (Or.inl (hdiag v))
        (fun hi h => hi.elim (fun hv => Or.inr (hvwClass hv h)) (fun hw => Or.inl (hwvClass hw h))) i
      left
      refine (show G.IsBipartiteWith (C v) (C w) from ⟨Set.disjoint_left.mpr ?_, ?_⟩).isBipartite
      · intro i hi hj
        apply he
        exact htrans hi ((hsym i w).trans hj)
      · intro i j hij
        exact (hall i).elim (fun hi => Or.inl ⟨hi, hvwClass hi hij⟩)
          (fun hi => Or.inr ⟨hi, hwvClass hi hij⟩)
  refine ⟨?_, hcases⟩
  let ev : Fin m ≃ C v := Fintype.equivOfCardEq (by simp [hcard])
  let ew : Fin m ≃ C w := Fintype.equivOfCardEq (by simp [hcard])
  let N : Matrix (Fin m) (Fin m) ℤ := fun i j => A (ev i).val (ew j).val
  refine ⟨N, fun i j => ?_, ?_⟩
  · by_cases h : G.Adj (ev i).val (ew j).val <;> simp [N, A, SimpleGraph.adjMatrix_apply, h]
  · ext i j
    have hmul : (N * Nᵀ) i j = (A ^ 2) (ev i).val (ev j).val := by
      rw [Matrix.mul_apply, pow_two, Matrix.mul_apply]
      change (∑ k, A (ev i).val (ew k).val * A (ev j).val (ew k).val) = _
      have hsymA (a b : V) : A a b = A b a := by
        change G.adjMatrix ℤ a b = G.adjMatrix ℤ b a
        simp only [SimpleGraph.adjMatrix_apply, G.adj_comm a b]
      calc
        _ = ∑ k, A (ev i).val (ew k).val * A (ew k).val (ev j).val :=
          Finset.sum_congr rfl (fun k _ => by rw [hsymA (ev j).val (ew k).val])
        _ = _ := ?_
      rw [ew.sum_comp (fun k : C w => A (ev i).val k.val * A k.val (ev j).val),
        ← Finset.sum_subtype (Finset.univ.filter (fun k => k ∈ C w))
          (fun k => by simp) (fun k => A (ev i).val k * A k (ev j).val)]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hk
      have hn : ¬G.Adj (ev i).val k := by
        intro h
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          htransport ((hsym _ _).trans (ev i).property) hvw h⟩)
      simp [A, SimpleGraph.adjMatrix_apply, hn]
    rw [hmul]
    have hh : K (ev i).val (ev j).val = 1 :=
      htrans ((hsym _ _).trans (ev i).property) (ev j).property
    have heq : (ev i).val = (ev j).val ↔ i = j :=
      ⟨fun h => ev.injective (Subtype.ext h), fun h => congrArg (fun k => (ev k).val) h⟩
    simp only [K, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, heq] at hh
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
    change (A ^ 2) (ev i).val (ev j).val = (q : ℤ) • (if i = j then 1 else 0) + 1
    omega


private noncomputable def rowDefect (d : ℕ) (v : V) : ℝ :=
  ((d : ℝ) - G.degree v) + ∑ w, (defectMatrix G d v w : ℝ) ^ 2

private theorem rowDefect_nonneg {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (v : V) :
    0 ≤ rowDefect G d v := by
  exact add_nonneg (sub_nonneg.mpr (by exact_mod_cast hdeg v))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem one_le_rowDefect_of_entry {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    {v w : V} (h : defectMatrix G d v w ≠ 0) : 1 ≤ rowDefect G d v := by
  have h₁ : (1 : ℝ) ≤ (defectMatrix G d v w : ℝ) ^ 2 := by
    exact_mod_cast (show (1 : ℤ) ≤ defectMatrix G d v w ^ 2 from by
      have hh := sq_pos_of_ne_zero h
      omega)
  exact h₁.trans ((Finset.single_le_sum (fun j _ => sq_nonneg (defectMatrix G d v j : ℝ))
    (Finset.mem_univ w)).trans (le_add_of_nonneg_left
      (sub_nonneg.mpr (by exact_mod_cast hdeg v))))

private theorem one_le_rowDefect_of_degree {d : ℕ} {v : V} (h : G.degree v < d) :
    1 ≤ rowDefect G d v := by
  have hh : (G.degree v : ℝ) + 1 ≤ d := by exact_mod_cast h
  exact (show (1 : ℝ) ≤ d - G.degree v by linarith).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem connected_defect_bound [Nonempty V] (hconn : G.Connected) {d : ℕ}
    (hnozero : (∀ v, G.degree v = d) → defectMatrix G d ≠ 0) (hdeg : ∀ v, G.degree v ≤ d) :
    (Fintype.card V : ℝ) / projectivePlaneBallBound d ≤ ∑ v, rowDefect G d v := by
  have hB : (1 : ℝ) ≤ projectivePlaneBallBound d := by
    exact_mod_cast (show 1 ≤ projectivePlaneBallBound d by
      unfold projectivePlaneBallBound
      omega)
  by_cases hsmall : Fintype.card V ≤ projectivePlaneBallBound d
  · have hcount : (Fintype.card V : ℝ) / projectivePlaneBallBound d ≤ 1 :=
      (div_le_one (by linarith)).mpr (by exact_mod_cast hsmall)
    apply hcount.trans
    suffices ∃ v, 1 ≤ rowDefect G d v from by
      obtain ⟨v, hv⟩ := this
      exact hv.trans (Finset.single_le_sum (fun j _ => rowDefect_nonneg G hdeg j)
        (Finset.mem_univ v))
    by_cases hreg : ∀ v, G.degree v = d
    · have hn := hnozero hreg
      obtain ⟨v, w, h⟩ : ∃ v w, defectMatrix G d v w ≠ 0 := by
        by_contra! he
        exact hn (Matrix.ext fun v w => he v w)
      exact ⟨v, one_le_rowDefect_of_entry G hdeg h⟩
    · push Not at hreg
      obtain ⟨v, hv⟩ := hreg
      exact ⟨v, one_le_rowDefect_of_degree G (lt_of_le_of_ne (hdeg v) hv)⟩
  · calc
      _ ≤ (Fintype.card V : ℝ) := div_le_self (by positivity) hB
      _ = ∑ _v : V, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
        obtain ⟨w, hw⟩ := defectMatrix_row_nonzero_of_large G hconn hdeg (lt_of_not_ge hsmall) v
        exact one_le_rowDefect_of_entry G hdeg hw

private theorem defect_bound {d : ℕ} (hd : 3 ≤ d) (hplane : ¬HasProjectivePlane (d - 1))
    (hdeg : ∀ v, G.degree v ≤ d) :
    (Fintype.card V : ℝ) / projectivePlaneBallBound d ≤ ∑ v, rowDefect G d v := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let (C : G.ConnectedComponent) : Fintype C := inferInstanceAs (Fintype C.supp)
  let e : (Σ C : G.ConnectedComponent, C.supp) ≃ V :=
    Equiv.sigmaFiberEquiv G.connectedComponentMk
  have hrow (C : G.ConnectedComponent) (v : C) :
      rowDefect (G.induce C.supp) d v = rowDefect G d v.val := by
    have hclosed {u w : V} (hu : u ∈ C.supp) (haw : G.Adj u w) : w ∈ C.supp :=
      C.mem_supp_of_adj_mem_supp hu haw
    have hdegree := degree_induce_of_closed G C.supp hclosed v
    change (d - ((G.induce C.supp).degree v : ℝ)) +
      (∑ w : C, (defectMatrix (G.induce C.supp) d v w : ℝ) ^ 2) = _
    simp only [hdegree, rowDefect, defectMatrix_induce_of_closed G C.supp hclosed]
    congr 1
    rw [← Finset.sum_subtype (Finset.univ.filter (fun w => w ∈ C.supp))
      (fun w => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
      (fun w => (defectMatrix G d v.val w : ℝ) ^ 2)]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro w _ hw
    have hn : G.connectedComponentMk v.val ≠ G.connectedComponentMk w := by
      intro he
      apply hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm.trans v.property⟩
    simp [defectMatrix_other_component G d hn]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (C : G.ConnectedComponent) _ => by
    have : Nonempty C := C.nonempty_supp.to_subtype
    exact connected_defect_bound (G.induce C.supp) C.connected_toSimpleGraph
      (fun hreg hz => hplane ((regular_defectMatrix_zero (G.induce C.supp)
        C.connected_toSimpleGraph hd hreg hz).1))
      (fun v : C => (degree_induce_of_closed G C.supp
        (fun hu ha => C.mem_supp_of_adj_mem_supp hu ha) v).trans_le (hdeg v.val)))
  simp only [hrow, ← Finset.sum_div, ← Nat.cast_sum, ← Fintype.card_sigma] at hsum
  rw [Fintype.card_congr e] at hsum
  rw [← e.sum_comp (rowDefect G d)]
  change _ ≤ ∑ x : (Σ C : G.ConnectedComponent, C.supp), rowDefect G d x.2.val
  rwa [Fintype.sum_sigma]

private theorem sum_defect_spectral (d : ℕ) :
    (∑ v, ∑ w, (defectMatrix G d v w : ℝ) ^ 2) =
      ∑ v, (projectivePlaneGapPolynomial d (eigenvalue G v)) ^ 2 := by
  let f : Matrix V V ℤ →+* Matrix V V ℝ := (Int.castRingHom ℝ).mapMatrix
  let R := f (defectMatrix G d)
  let A := G.adjMatrix ℝ
  have hA : f (G.adjMatrix ℤ) = A := by
    ext i j
    by_cases h : G.Adj i j <;> simp [f, A, SimpleGraph.adjMatrix_apply, h]
  have hsmul (z : ℤ) : f (z • (1 : Matrix V V ℤ)) = (z : ℝ) • (1 : Matrix V V ℝ) := by
    ext i j
    change ((z • (1 : Matrix V V ℤ) : Matrix V V ℤ) i j : ℝ) =
      ((z : ℝ) • (1 : Matrix V V ℝ) : Matrix V V ℝ) i j
    simp only [Matrix.smul_apply, Matrix.one_apply]
    split <;> simp
  have hR : R = (A ^ 2 - ((d : ℝ) - 1) • 1) * (A ^ 2 - (d : ℝ) ^ 2 • 1) := by
    simp only [R, defectMatrix, map_mul, map_sub, map_pow, hA, hsmul, Int.cast_sub,
      Int.cast_natCast, Int.cast_one, Int.cast_pow]
  have ht : Rᵀ = R := by
    have htA : Aᵀ = A := G.transpose_adjMatrix
    rw [hR]
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_pow, htA]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    rw [mul_comm ((d : ℝ) ^ 2)]
    abel_nf
    simp
  have htrace : (∑ v, ∑ w, (defectMatrix G d v w : ℝ) ^ 2) = (R ^ 2).trace := by
    simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    have hs : R w v = R v w := congrFun (congrFun ht v) w
    rw [hs]
    rfl
  rw [htrace]
  let U := (adjHermitian G).eigenvectorUnitary
  let D := Matrix.diagonal (eigenvalue G)
  let T := conjStarAlgAut ℝ _ U
  have hspec : A = T D := by
    unfold A T D U eigenvalue
    simpa using (adjHermitian G).spectral_theorem
  have hh : R = T (Matrix.diagonal (projectivePlaneGapPolynomial d ∘ eigenvalue G)) := by
    have hmap : T ((D ^ 2 - ((d : ℝ) - 1) • 1) * (D ^ 2 - (d : ℝ) ^ 2 • 1)) = R := by
      rw [hR, hspec]
      simp only [map_mul, map_sub, map_pow, map_smul, map_one]
    rw [← hmap]
    congr 1
    have hdiag (r : ℝ) : D ^ 2 - r • (1 : Matrix V V ℝ) =
        Matrix.diagonal (fun i => eigenvalue G i ^ 2 - r) := by
      dsimp only [D]
      rw [Matrix.diagonal_pow]
      ext i j
      by_cases he : i = j
      · subst j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, Pi.pow_apply]
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ he,
          Matrix.one_apply_ne he, smul_zero, sub_zero]
    rw [hdiag, hdiag, Matrix.diagonal_mul_diagonal]
    rfl
  rw [hh, ← map_pow]
  dsimp only [T]
  rw [conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc]
  simp [Matrix.diagonal_pow, Matrix.trace, Function.comp_def]

private theorem sum_rowDefect (d : ℕ) :
    (∑ v, rowDefect G d v) = ((d : ℝ) * Fintype.card V - ∑ i, eigenvalue G i ^ 2) +
      ∑ i, projectivePlaneGapPolynomial d (eigenvalue G i) ^ 2 := by
  simp only [rowDefect, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sum_defect_spectral, ← sum_eigenvalue_sq,
    mul_comm (Fintype.card V : ℝ)]

-- In the nonbipartite case the cube has trace 13 · 4 modulo three,
-- whereas the finite-field trace identity forces its trace to vanish.
private theorem d4_regular_defectMatrix_ne_zero [Nonempty V] (hconn : G.Connected)
    (hbip : ¬G.IsBipartite) (hreg : ∀ v, G.degree v = 4) :
    defectMatrix G 4 ≠ 0 := by
  intro hz
  obtain ⟨hn, hs⟩ := (regular_defectMatrix_zero G hconn (by decide : 3 ≤ 4) hreg hz).2.resolve_left hbip
  have hn' : Fintype.card V = 13 := hn
  let f : Matrix V V ℤ →+* Matrix V V (ZMod 3) := (Int.castRingHom (ZMod 3)).mapMatrix
  have hf : f (G.adjMatrix ℤ) = G.adjMatrix (ZMod 3) := by
    ext i j
    by_cases he : G.Adj i j <;> simp [f, SimpleGraph.adjMatrix_apply, he]
  let J : Matrix V V (ZMod 3) := Matrix.of (fun _ _ => 1)
  have hs' : G.adjMatrix (ZMod 3) ^ 2 = J := by
    rw [← hf, ← map_pow, hs]
    ext i j
    change (((((4 : ℤ) - 1) • 1 + Matrix.of (fun _ _ => 1) : Matrix V V ℤ) i j) :
      ZMod 3) = 1
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply]
    split <;> decide
  have ht : (G.adjMatrix (ZMod 3) ^ 3).trace = 0 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [ZMod.trace_pow_card]
    simp
  rw [pow_succ', hs'] at ht
  have hdiag (i : V) : (G.adjMatrix (ZMod 3) * J) i i = 4 := by
    rw [G.adjMatrix_mul_apply]
    simp only [J, Matrix.of_apply, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      hreg, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have he : (G.adjMatrix (ZMod 3) * J).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, hdiag, Finset.sum_const, Finset.card_univ, hn']
    exact (by decide : (13 : ℕ) • (4 : ZMod 3) = 1)
  rw [he] at ht
  exact one_ne_zero ht

/-- The combined degree deficit and squared spectral defect, per vertex. -/
theorem projectivePlane_spectral_defect [Nonempty V] {d : ℕ} (hd : 3 ≤ d)
    (hplane : ¬HasProjectivePlane (d - 1)) (hdeg : ∀ v, G.degree v ≤ d) :
    1 / (projectivePlaneBallBound d : ℝ) ≤
      (d - (∑ i, eigenvalue G i ^ 2) / Fintype.card V) +
        (∑ i, (projectivePlaneGapPolynomial d (eigenvalue G i)) ^ 2) / Fintype.card V := by
  have h := defect_bound G hd hplane hdeg
  rw [sum_rowDefect] at h
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have h' := (div_le_div_iff_of_pos_right hn).mpr h
  rw [div_div, mul_comm (projectivePlaneBallBound d : ℝ), ← div_div, div_self hn.ne',
    add_div, sub_div, mul_div_cancel_right₀ _ hn.ne'] at h'
  exact h'


end Graph


section Quartic

private noncomputable def quartic (D s x : ℝ) : ℝ :=
  (D + 2 * s ^ 2 / (D + 2 * s) - x) * (x + s) ^ 2 * (x + D)

private noncomputable def penalizedQuartic (D s x : ℝ) : ℝ :=
  quartic D s x - projectivePlaneGapPolynomial D x ^ 2 / (4 * D ^ 4)

private theorem quartic_scaled (D s x : ℝ) (ha : D + 2 * s ≠ 0) :
    (D + 2 * s) * quartic D s x =
      (D ^ 2 + 2 * D * s + 2 * s ^ 2 - (D + 2 * s) * x) * (x + s) ^ 2 * (x + D) := by
  unfold quartic
  field_simp

private theorem quartic_endpoints {D s x : ℝ} (hd : 0 < D) (hs : 0 ≤ s) :
    quartic D s x - quartic D s D = (x - s) * (D - x) *
      (x ^ 2 + ((D + s) * (D + 4 * s) * x +
        s * (3 * D ^ 2 + 6 * D * s + 2 * s ^ 2)) / (D + 2 * s)) := by
  have ha : 0 < D + 2 * s := by linarith
  apply (mul_right_inj' ha.ne').mp
  rw [mul_sub, quartic_scaled _ _ _ ha.ne', quartic_scaled _ _ _ ha.ne']
  field_simp
  ring

private theorem penalized_nonneg {D s x : ℝ} (hd : 0 < D) (hs : 0 ≤ s)
    (hsd : s ≤ D) (hs2 : s ^ 2 = D - 1) (hx : |x| ≤ D) :
    0 ≤ penalizedQuartic D s x := by
  have ⟨hl, hr⟩ := abs_le.mp hx
  let a := (x - s) ^ 2 * (D ^ 2 - x ^ 2)
  let b := (D - x) * (x + s) ^ 2 * (x + D)
  have ha : a ≤ 4 * D ^ 4 := by
    have h₁ : (x - s) ^ 2 ≤ 4 * D ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * D - (x - s) by linarith)
        (show 0 ≤ 2 * D + (x - s) by linarith)]
    have h₂ : 0 ≤ D ^ 2 - x ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ D - x by linarith) (show 0 ≤ D + x by linarith)]
    calc
      a ≤ (4 * D ^ 2) * (D ^ 2 - x ^ 2) := mul_le_mul_of_nonneg_right h₁ h₂
      _ ≤ (4 * D ^ 2) * D ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) (by positivity)
      _ = _ := by ring
  have hb : 0 ≤ b := by
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  have hP : projectivePlaneGapPolynomial D x ^ 2 = a * b := by
    unfold projectivePlaneGapPolynomial
    rw [← hs2]
    dsimp [a, b]
    ring
  have hf : b ≤ quartic D s x := by
    have hh : 0 ≤ 2 * s ^ 2 / (D + 2 * s) * (x + s) ^ 2 * (x + D) := by
      have : 0 ≤ x + D := by linarith
      positivity
    unfold quartic
    dsimp [b]
    linarith only [hh]
  unfold penalizedQuartic
  rw [sub_nonneg, hP, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right ha hb).trans (by
    rw [mul_comm (4 * D ^ 4)]
    exact mul_le_mul_of_nonneg_right hf (by positivity))

private theorem penalized_above_endpoint {D s x : ℝ} (hd : 0 < D) (hs : 0 ≤ s)
    (hs2 : s ^ 2 = D - 1) (hl : s ≤ x) (hr : x ≤ D) :
    quartic D s D ≤ penalizedQuartic D s x := by
  have hx : 0 ≤ x := hs.trans hl
  have hxs : 0 ≤ x - s := sub_nonneg.mpr hl
  have hdx : 0 ≤ D - x := sub_nonneg.mpr hr
  let a := (x - s) * (D - x)
  let b := x * (D + x)
  have ha : 0 ≤ a := mul_nonneg hxs hdx
  have hb : 0 ≤ b := mul_nonneg hx (by positivity)
  have hP : projectivePlaneGapPolynomial D x ^ 2 = a ^ 2 * (x + s) ^ 2 * (D + x) ^ 2 := by
    unfold projectivePlaneGapPolynomial
    rw [← hs2]
    dsimp [a]
    ring
  have h₁ : (x + s) ^ 2 ≤ 4 * x ^ 2 := by
    nlinarith [mul_nonneg hxs (show 0 ≤ 3 * x + s by positivity)]
  have h₂ : a * b ≤ D ^ 4 := by
    have hdx₂ : (D - x) * (D + x) ≤ D ^ 2 := by nlinarith [sq_nonneg x]
    calc
      a * b = (x - s) * x * ((D - x) * (D + x)) := by dsimp [a, b]; ring
      _ ≤ (x - s) * x * D ^ 2 := mul_le_mul_of_nonneg_left hdx₂ (mul_nonneg hxs hx)
      _ ≤ D * D * D ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have h₃ : a * b ≤ quartic D s x - quartic D s D := by
    rw [quartic_endpoints hd hs]
    apply mul_le_mul_of_nonneg_left _ ha
    dsimp [b]
    have hden : 0 < D + 2 * s := by positivity
    have hnum : (x * D) * (D + 2 * s) ≤
        (D + s) * (D + 4 * s) * x + s * (3 * D ^ 2 + 6 * D * s + 2 * s ^ 2) := by
      have hh : 0 ≤ (3 * D * s + 4 * s ^ 2) * x +
          s * (3 * D ^ 2 + 6 * D * s + 2 * s ^ 2) := by positivity
      linarith only [hh]
    linarith only [(le_div_iff₀ hden).mpr hnum]
  have h₄ : projectivePlaneGapPolynomial D x ^ 2 ≤
      (quartic D s x - quartic D s D) * (4 * D ^ 4) := by
    calc
      _ = a ^ 2 * (x + s) ^ 2 * (D + x) ^ 2 := hP
      _ ≤ a ^ 2 * (4 * x ^ 2) * (D + x) ^ 2 := by gcongr
      _ = (a * b) * (4 * (a * b)) := by dsimp [b]; ring
      _ ≤ (a * b) * (4 * D ^ 4) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
  have hh := (div_le_iff₀ (show 0 < 4 * D ^ 4 by positivity)).mpr h₄
  unfold penalizedQuartic
  linarith only [hh]

private theorem penalized_lipschitz {D s x y : ℝ} (hd : 3 ≤ D) (hs : 0 ≤ s)
    (hsd : s ≤ D) (hx : |x| ≤ D) (hy : |y| ≤ D) :
    |penalizedQuartic D s x - penalizedQuartic D s y| ≤ 48 * D ^ 3 * |x - y| := by
  let a := D + 2 * s ^ 2 / (D + 2 * s)
  let P := projectivePlaneGapPolynomial D
  let p' (t : ℝ) := 2 * t * (t ^ 2 - D ^ 2) + (t ^ 2 - (D - 1)) * (2 * t)
  let f' (t : ℝ) := -(t + s) ^ 2 * (t + D) +
    (a - t) * (2 * (t + s)) * (t + D) + (a - t) * (t + s) ^ 2
  let g' (t : ℝ) := f' t - 2 * P t * p' t / (4 * D ^ 4)
  have hd0 : 0 < D := by linarith
  have ha₁ : D ≤ a := by
    dsimp [a]
    exact le_add_of_nonneg_right (by positivity)
  have ha₂ : a ≤ 2 * D := by
    have ha : 0 < D + 2 * s := by positivity
    have h : 2 * s ^ 2 / (D + 2 * s) ≤ D := (div_le_iff₀ ha).mpr (by
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hsd), sq_nonneg D])
    dsimp [a]
    linarith
  have hp (t : ℝ) : HasDerivAt P (p' t) t := by
    have h := (hasDerivAt_id t).pow 2
    convert (h.sub_const (D - 1)).mul (h.sub_const (D ^ 2)) using 1
    · rfl
    · norm_num [p', id]
  have hf (t : ℝ) : HasDerivAt (quartic D s) (f' t) t := by
    have h := hasDerivAt_id t
    convert ((h.const_sub a).mul ((h.add_const s).pow 2)).mul (h.add_const D) using 1
    · rfl
    · norm_num [f', id]
      ring
  have hg (t : ℝ) : HasDerivAt (penalizedQuartic D s) (g' t) t := by
    convert (hf t).sub (((hp t).pow 2).div_const (4 * D ^ 4)) using 1
    · rfl
    · simp [g', mul_assoc]
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (-D) D) : ‖g' t‖ ≤ 48 * D ^ 3 := by
    have ht' : |t| ≤ D := abs_le.mpr ht
    have ht2 : t ^ 2 ≤ D ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ D - t from sub_nonneg.mpr ht.2)
        (show 0 ≤ D + t by linarith [ht.1])]
    have hA : |a - t| ≤ 3 * D := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hS : |t + s| ≤ 2 * D := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hD : |t + D| ≤ 2 * D := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hQ : |t ^ 2 - (D - 1)| ≤ D ^ 2 := by
      have hq : D - 1 ≤ D ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ D - 1 by linarith) hd0.le]
      exact abs_le.mpr ⟨by linarith [sq_nonneg t], by linarith⟩
    have hE : |t ^ 2 - D ^ 2| ≤ D ^ 2 :=
      abs_le.mpr ⟨by linarith [sq_nonneg t], by linarith [sq_nonneg D]⟩
    have hP : |P t| ≤ D ^ 4 := by
      unfold P projectivePlaneGapPolynomial
      rw [abs_mul]
      calc
        _ ≤ D ^ 2 * D ^ 2 := mul_le_mul hQ hE (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hp' : |p' t| ≤ 4 * D ^ 3 := by
      calc
        _ ≤ |2 * t * (t ^ 2 - D ^ 2)| + |(t ^ 2 - (D - 1)) * (2 * t)| :=
          abs_add_le ..
        _ ≤ 2 * D * D ^ 2 + D ^ 2 * (2 * D) := by
          simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
          gcongr
        _ = _ := by ring
    have hf' : |f' t| ≤ 44 * D ^ 3 := by
      calc
        _ ≤ |-(t + s) ^ 2 * (t + D)| +
            |(a - t) * (2 * (t + s)) * (t + D)| + |(a - t) * (t + s) ^ 2| :=
          (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
        _ ≤ (2 * D) ^ 2 * (2 * D) + 3 * D * (2 * (2 * D)) * (2 * D) +
            3 * D * (2 * D) ^ 2 := by
          simp only [abs_mul, abs_neg, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
          gcongr
        _ = _ := by ring
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |f' t| + |2 * P t * p' t / (4 * D ^ 4)| := by
        change |f' t - 2 * P t * p' t / (4 * D ^ 4)| ≤ _
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (f' t) (-(2 * P t * p' t / (4 * D ^ 4)))
      _ ≤ 44 * D ^ 3 + 2 * D ^ 4 * (4 * D ^ 3) / (4 * D ^ 4) := by
        simp only [abs_div, abs_mul, abs_pow, abs_of_pos hd0,
          abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
          abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]
        gcongr
      _ ≤ _ := by
        have h : 2 * D ^ 4 * (4 * D ^ 3) / (4 * D ^ 4) = 2 * D ^ 3 := by
          field_simp
        rw [h]
        nlinarith [show 0 ≤ D ^ 3 by positivity]
  have h := (convex_Icc (-D) D).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hg t).hasDerivWithinAt) hbound (abs_le.mp hy) (abs_le.mp hx)
  simpa only [Real.norm_eq_abs] using h

open Classical in
private theorem penalized_tail_count {V : Type*} [Fintype V] [Nonempty V]
    {d : ℕ} (hd : 4 ≤ d) (x : V → ℝ) (habs : ∀ i, |x i| ≤ d)
    (h₁ : ∑ i, x i = 0) (h₂ : ∑ i, x i ^ 2 ≤ (d : ℝ) * Fintype.card V)
    (h₃ : 0 ≤ ∑ i, x i ^ 3)
    (h₄ : ∑ i, ((4 * (d : ℝ) - 1) * x i ^ 2 - x i ^ 4) ≤
      2 * (d : ℝ) ^ 2 * Fintype.card V)
    (hdef : (Fintype.card V : ℝ) / projectivePlaneBallBound d ≤
      ((d : ℝ) * Fintype.card V - ∑ i, x i ^ 2) +
        ∑ i, projectivePlaneGapPolynomial d (x i) ^ 2) :
    2 * Fintype.card {i // Real.sqrt ((d : ℝ) - 1) - projectivePlaneGap d ≤ x i} <
      Fintype.card V := by
  let D : ℝ := d
  let B : ℝ := projectivePlaneBallBound d
  let M : ℝ := 4 * D ^ 4
  let L : ℝ := 48 * D ^ 3
  let s := Real.sqrt (D - 1)
  let F := quartic D s D
  let δ := projectivePlaneGap d
  let g := penalizedQuartic D s
  let n : ℝ := Fintype.card V
  have hd' : 4 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hB : 1 ≤ B := by
    dsimp [B]
    exact_mod_cast (show 1 ≤ projectivePlaneBallBound d by unfold projectivePlaneBallBound; omega)
  have hD : 0 < D := by linarith
  have hM : 1 ≤ M := by
    dsimp [M]
    nlinarith [show (1 : ℝ) ^ 4 ≤ D ^ 4 from pow_le_pow_left₀ zero_le_one (by linarith) _]
  have hL : 0 < L := by dsimp [L]; positivity
  have hBM : 1 ≤ B * M := by
    simpa only [one_mul] using mul_le_mul hB hM zero_le_one (by linarith : 0 ≤ B)
  have hBMpos : 0 < B * M := by linarith
  have hδ : L * δ = 1 / (B * M) := by
    change L * (1 / (B * M * L)) = _
    field_simp
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hsd : s ≤ D := by
    by_contra! h
    nlinarith [mul_pos (show 0 < s + D by positivity) (sub_pos.mpr h),
      mul_nonneg hD.le (show 0 ≤ D - 1 by linarith)]
  let a := D + 2 * s
  let b := D ^ 2 + 2 * D * s + 2 * s ^ 2
  let C := D * (D - 3)
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 1 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hD.le (show 0 ≤ D - 4 by linarith)]
  have hc3 : b - a ^ 2 ≤ 0 := by
    dsimp [b, a]
    nlinarith [mul_nonneg hD.le hs, sq_nonneg s]
  have hC : D ^ 2 + s ^ 2 - (4 * D - 1) = C := by dsimp [C]; linarith
  have hvalue : a * F / 2 = a * (2 * D ^ 2) + a * C * D + b * s ^ 2 * D := by
    rw [← hC]
    dsimp only [F, a]
    rw [quartic_scaled _ _ _ ha.ne']
    dsimp [C, b]
    linear_combination (D * (D - 1) * (D + 2 * s)) * hs2
  have hF : 1 ≤ F := by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    dsimp only [a, F]
    rw [quartic_scaled _ _ _ ha.ne']
    have he : D ^ 2 + 2 * D * s + 2 * s ^ 2 - (D + 2 * s) * D = 2 * s ^ 2 := by ring
    rw [he]
    have hprod : (2 : ℝ) * 1 * 1 * (D + D) ≤ 2 * s ^ 2 * (D + s) ^ 2 * (D + D) := by
      gcongr
      · linarith
      · nlinarith [sq_nonneg (D + s - 1)]
    linarith
  have hsumF : (∑ i, quartic D s (x i)) ≤ F / 2 * n - C * (D * n - ∑ i, x i ^ 2) := by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    rw [Finset.mul_sum]
    have hexp (t : ℝ) : a * quartic D s t =
        a * ((4 * D - 1) * t ^ 2 - t ^ 4) + a * C * t ^ 2 + (b - a ^ 2) * t ^ 3 +
          (b * (2 * D * s + s ^ 2) - a * D * s ^ 2) * t + b * s ^ 2 * D := by
      dsimp only [a]
      rw [quartic_scaled _ _ _ ha.ne', ← hC]
      dsimp [b]
      ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      h₁, Finset.card_univ, nsmul_eq_mul, mul_zero, add_zero]
    have hm := mul_le_mul_of_nonneg_left h₄ ha.le
    change a * (∑ i, ((4 * D - 1) * x i ^ 2 - x i ^ 4)) ≤ a * (2 * D ^ 2 * n) at hm
    have hcube := mul_nonpos_of_nonpos_of_nonneg hc3 h₃
    have hcalc : a * (F / 2 * n - C * (D * n - ∑ i, x i ^ 2)) =
        a * (2 * D ^ 2 * n) + a * C * (∑ i, x i ^ 2) + b * s ^ 2 * D * n := by
      linear_combination n * hvalue
    rw [hcalc]
    dsimp only [n] at *
    linarith only [hm, hcube]
  have hsumG : (∑ i, g (x i)) ≤ F / 2 * n - n / (B * M) := by
    have hn2 : 0 ≤ D * n - ∑ i, x i ^ 2 := sub_nonneg.mpr h₂
    have hcM : 1 ≤ C * M := by
      simpa only [one_mul] using mul_le_mul hc hM zero_le_one (by linarith : 0 ≤ C)
    have hdef' : n / B ≤ C * M * (D * n - ∑ i, x i ^ 2) +
        ∑ i, projectivePlaneGapPolynomial D (x i) ^ 2 := by
      refine hdef.trans (add_le_add_left ?_ _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcM hn2
    have hpen' := (div_le_div_iff_of_pos_right (show 0 < M by linarith)).mpr hdef'
    rw [div_div, add_div] at hpen'
    have he (t : ℝ) : C * M * t / M = C * t := by
      rw [mul_right_comm, mul_div_cancel_right₀ _ (show M ≠ 0 by linarith)]
    rw [he] at hpen'
    change (∑ i, (quartic D s (x i) - projectivePlaneGapPolynomial D (x i) ^ 2 / M)) ≤ _
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    linarith only [hsumF, hpen']
  let T := Finset.univ.filter (fun i => s - δ ≤ x i)
  by_contra! hbad
  have hcount : n ≤ 2 * (T.card : ℝ) := by
    dsimp only [n]
    exact_mod_cast (show Fintype.card V ≤ 2 * T.card by
      simpa only [T, Fintype.card_subtype] using hbad)
  have hFδ : 0 ≤ F - L * δ := by
    rw [hδ]
    linarith [(div_le_one hBMpos).mpr hBM]
  have hpoint (i : V) : (if s - δ ≤ x i then F - L * δ else 0) ≤ g (x i) := by
    split_ifs with h
    · by_cases hi : s ≤ x i
      · have htop := penalized_above_endpoint hD hs hs2 hi (abs_le.mp (habs i)).2
        have hp : 0 ≤ 1 / (B * M) := by positivity
        rw [hδ]
        change _ ≤ penalizedQuartic D s (x i)
        linarith
      · have htail := penalized_lipschitz (show 3 ≤ D by linarith) hs hsd (habs i)
          (by simpa [abs_of_nonneg hs] using hsd : |s| ≤ D)
        have he : g s = F := by
          have hz : projectivePlaneGapPolynomial D s = 0 := by
            simp [projectivePlaneGapPolynomial, hs2]
          have he := quartic_endpoints (x := s) hD hs
          simp only [sub_self, zero_mul] at he
          simp [g, penalizedQuartic, hz, sub_eq_zero.mp he, F]
        have ha' : |x i - s| ≤ δ := by rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hi))]; linarith
        change |g (x i) - g s| ≤ L * |x i - s| at htail
        rw [he] at htail
        linarith [(abs_le.mp htail).1, mul_le_mul_of_nonneg_left ha' hL.le]
    · exact penalized_nonneg hD hs hsd hs2 (habs i)
  have hlow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hlow
  change (T.card : ℝ) * (F - L * δ) ≤ _ at hlow
  have hmass := mul_le_mul_of_nonneg_right hcount hFδ
  have hcalc : n * (L * δ) = n / (B * M) := by rw [hδ, mul_one_div]
  have hpos : 0 < n / (B * M) := div_pos hn hBMpos
  linarith only [hsumG, hlow, hmass, hcalc, hpos]

end Quartic


section Medians

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Nonempty V] in
private theorem defect_bound_for_spectrum {d : ℕ} (hd : 3 ≤ d)
    (hplane : ¬HasProjectivePlane (d - 1)) (hdeg : ∀ v, G.degree v ≤ d) :
    (Fintype.card V : ℝ) / projectivePlaneBallBound d ≤
      ((d : ℝ) * Fintype.card V - ∑ i, eigenvalue G i ^ 2) +
        ∑ i, projectivePlaneGapPolynomial d (eigenvalue G i) ^ 2 := by
  simpa only [sum_rowDefect] using defect_bound G hd hplane hdeg

private theorem upper_median_lt_of_tail_count (t : ℝ)
    (ht : 2 * Fintype.card {i // t ≤ eigenvalue G i} < Fintype.card V) :
    (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ < t := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let mid : Fin n := ⟨(n - 1) / 2, by omega⟩
  change (adjHermitian G).eigenvalues₀ mid < t
  by_contra! h
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f (i : Fin ((n - 1) / 2 + 1)) : {j // t ≤ eigenvalue G j} :=
    ⟨reorder ⟨i.val, by have := i.isLt; omega⟩, by
      change t ≤ (adjHermitian G).eigenvalues₀ (reorder.symm (reorder _))
      rw [Equiv.symm_apply_apply]
      exact h.trans ((adjHermitian G).eigenvalues₀_antitone (by
        change i.val ≤ (n - 1) / 2
        have := i.isLt
        omega))⟩
  have hcount := Fintype.card_le_of_injective f (fun a b he => by
    have hh := congrArg (fun i : Fin n => i.val) (reorder.injective (congrArg Subtype.val he))
    exact Fin.ext hh)
  rw [Fintype.card_fin] at hcount
  change 2 * Fintype.card {i // t ≤ eigenvalue G i} < n at ht
  omega

private theorem lower_median_gt_of_tail_count (t : ℝ)
    (ht : 2 * Fintype.card {i // eigenvalue G i ≤ t} < Fintype.card V) :
    t < (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let mid : Fin n := ⟨n / 2, by omega⟩
  change t < (adjHermitian G).eigenvalues₀ mid
  by_contra! h
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f (i : Fin (n - n / 2)) : {j // eigenvalue G j ≤ t} :=
    ⟨reorder ⟨n / 2 + i.val, by have := i.isLt; omega⟩, by
      change (adjHermitian G).eigenvalues₀ (reorder.symm (reorder _)) ≤ t
      rw [Equiv.symm_apply_apply]
      exact ((adjHermitian G).eigenvalues₀_antitone (by
        change n / 2 ≤ n / 2 + i.val
        omega)).trans h⟩
  have hcount := Fintype.card_le_of_injective f (fun a b he => by
    have hh := congrArg Fin.val (reorder.injective (congrArg Subtype.val he))
    change n / 2 + a.val = n / 2 + b.val at hh
    exact Fin.ext (by omega))
  rw [Fintype.card_fin] at hcount
  change 2 * Fintype.card {i // eigenvalue G i ≤ t} < n at ht
  omega

/-- A uniform strict upper-median gap at degrees with no projective plane. -/
theorem mohar_non_pp_upper_gap {d : ℕ} (hd : 4 ≤ d)
    (hplane : ¬HasProjectivePlane (d - 1)) (hdeg : ∀ v, G.degree v ≤ d) :
    (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ <
      Real.sqrt ((d : ℝ) - 1) - projectivePlaneGap d := by
  apply upper_median_lt_of_tail_count
  exact penalized_tail_count hd (eigenvalue G) (abs_eigenvalue_le G hdeg)
    (sum_eigenvalue G) (sum_eigenvalue_sq_le G hdeg) (sum_eigenvalue_cube_nonneg G)
    (sum_eigenvalue_moment_bound G d) (defect_bound_for_spectrum G (by omega) hplane hdeg)

/-- The strict lower-median gap when the graph has zero cubic trace. -/
theorem mohar_non_pp_triangle_free_lower_gap {d : ℕ} (hd : 4 ≤ d)
    (hplane : ¬HasProjectivePlane (d - 1)) (hdeg : ∀ v, G.degree v ≤ d)
    (htriangle : (G.adjMatrix ℝ ^ 3).trace = 0) :
    -Real.sqrt ((d : ℝ) - 1) + projectivePlaneGap d <
      (adjHermitian G).eigenvalues₀
        ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  apply lower_median_gt_of_tail_count
  have hc : (∑ i, eigenvalue G i ^ 3) = 0 := (trace_adj_pow_eq G 3).symm.trans htriangle
  have hs₂ (i : V) : (-eigenvalue G i) ^ 2 = eigenvalue G i ^ 2 := by ring
  have hs₃ (i : V) : (-eigenvalue G i) ^ 3 = -(eigenvalue G i ^ 3) := by ring
  have hs₄ (i : V) : (-eigenvalue G i) ^ 4 = eigenvalue G i ^ 4 := by ring
  have hp (i : V) : projectivePlaneGapPolynomial d (-eigenvalue G i) =
      projectivePlaneGapPolynomial d (eigenvalue G i) := by
    simp only [projectivePlaneGapPolynomial, hs₂ i]
  have ht := penalized_tail_count hd (fun i => -eigenvalue G i)
    (fun i => by simpa only [abs_neg] using abs_eigenvalue_le G hdeg i)
    (by simp [Finset.sum_neg_distrib, sum_eigenvalue G])
    (by simpa only [hs₂] using sum_eigenvalue_sq_le G hdeg)
    (by simp [hs₃, Finset.sum_neg_distrib, hc])
    (by simpa only [hs₂, hs₄] using sum_eigenvalue_moment_bound G d)
    (by simpa only [hs₂, hp] using defect_bound_for_spectrum G (by omega) hplane hdeg)
  have he (i : V) : Real.sqrt ((d : ℝ) - 1) - projectivePlaneGap d ≤ -eigenvalue G i ↔
      eigenvalue G i ≤ -Real.sqrt ((d : ℝ) - 1) + projectivePlaneGap d :=
    ⟨fun h => by linarith, fun h => by linarith⟩
  simpa only [he] using ht

/-- The degree-four gap on connected nonbipartite graphs. -/
theorem mohar_d4_connected_nonbipartite_upper_gap (hconn : G.Connected)
    (hbip : ¬G.IsBipartite) (hdeg : ∀ v, G.degree v ≤ 4) :
    (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ <
      Real.sqrt 3 - 1 / 166723584 := by
  have h := connected_defect_bound G hconn (d4_regular_defectMatrix_ne_zero G hconn hbip) hdeg
  have hdef : (Fintype.card V : ℝ) / projectivePlaneBallBound 4 ≤
      (4 * (Fintype.card V : ℝ) - ∑ i, eigenvalue G i ^ 2) +
        ∑ i, projectivePlaneGapPolynomial 4 (eigenvalue G i) ^ 2 := by
    simpa only [sum_rowDefect, Nat.cast_ofNat] using h
  have ht := penalized_tail_count (d := 4) (by decide) (eigenvalue G) (abs_eigenvalue_le G hdeg)
    (sum_eigenvalue G) (sum_eigenvalue_sq_le G hdeg) (sum_eigenvalue_cube_nonneg G)
    (sum_eigenvalue_moment_bound G 4) (by simpa only [Nat.cast_ofNat] using hdef)
  have hm := upper_median_lt_of_tail_count G _ ht
  simpa only [Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num,
    show projectivePlaneGap 4 = 1 / 166723584 by
      norm_num [projectivePlaneGap, projectivePlaneBallBound]] using hm

theorem mohar_d7_upper_gap (hdeg : ∀ v, G.degree v ≤ 7) :
    (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ <
      Real.sqrt 6 - 1 / 47752317312 := by
  simpa only [Nat.cast_ofNat, show (7 : ℝ) - 1 = 6 by norm_num,
    show projectivePlaneGap 7 = 1 / 47752317312 by
      norm_num [projectivePlaneGap, projectivePlaneBallBound]] using
    (mohar_non_pp_upper_gap G (d := 7) (by decide) not_hasProjectivePlane_six hdeg)

theorem mohar_d7_triangle_free_lower_gap (hdeg : ∀ v, G.degree v ≤ 7)
    (htriangle : (G.adjMatrix ℝ ^ 3).trace = 0) :
    -Real.sqrt 6 + 1 / 47752317312 <
      (adjHermitian G).eigenvalues₀
        ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  simpa only [Nat.cast_ofNat, show (7 : ℝ) - 1 = 6 by norm_num,
    show projectivePlaneGap 7 = 1 / 47752317312 by
      norm_num [projectivePlaneGap, projectivePlaneBallBound]] using
    (mohar_non_pp_triangle_free_lower_gap G (d := 7) (by decide)
      not_hasProjectivePlane_six hdeg htriangle)

theorem mohar_d11_upper_gap (hplane : ¬HasProjectivePlane 10) (hdeg : ∀ v, G.degree v ≤ 11) :
    (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1) / 2, by have := Fintype.card_pos (α := V); omega⟩ <
      Real.sqrt 10 - 1 / 4572158008704 := by
  simpa only [Nat.cast_ofNat, show (11 : ℝ) - 1 = 10 by norm_num,
    show projectivePlaneGap 11 = 1 / 4572158008704 by
      norm_num [projectivePlaneGap, projectivePlaneBallBound]] using
    (mohar_non_pp_upper_gap G (d := 11) (by decide) hplane hdeg)

theorem mohar_d11_triangle_free_lower_gap (hplane : ¬HasProjectivePlane 10)
    (hdeg : ∀ v, G.degree v ≤ 11) (htriangle : (G.adjMatrix ℝ ^ 3).trace = 0) :
    -Real.sqrt 10 + 1 / 4572158008704 <
      (adjHermitian G).eigenvalues₀
        ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  simpa only [Nat.cast_ofNat, show (11 : ℝ) - 1 = 10 by norm_num,
    show projectivePlaneGap 11 = 1 / 4572158008704 by
      norm_num [projectivePlaneGap, projectivePlaneBallBound]] using
    (mohar_non_pp_triangle_free_lower_gap G (d := 11) (by decide) hplane hdeg htriangle)

end Medians

end MoharGeneral
