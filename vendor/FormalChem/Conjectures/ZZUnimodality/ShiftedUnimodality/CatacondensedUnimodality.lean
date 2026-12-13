import Conjectures.ZZUnimodality.ShiftedUnimodality.ForestRepresentation
import Conjectures.ZZUnimodality.ShiftedUnimodality.MatchingTail
import Conjectures.ZZUnimodality.ShiftedUnimodality.ShiftedWindowAndSmallOrders
import Conjectures.ZZUnimodality.ShiftedUnimodality.SellittoGeometry
import Conjectures.ZZUnimodality.ShiftedUnimodality.LVZTable
import Conjectures.ZZUnimodality.HexagonalSystems.UnboundedLogConcavityFailure

/-!
The kernel proves the shifted small-graph theorem `small_graph_unimodal`, the rooted
recurrences, the reduction of the forest variance bound to `BoxCertificateHolds`,
and both unbounded tails (`large_L_single` and `large_g_scalar`).

The general results `forest_shift_unimodal`, `catacondensed_unimodal`,
`sellitto_C52_unimodal` and `comb_unimodal` take two explicit premises:
the LVZ inputs for the particular finite forest and the finite box certificate.
-/

namespace ZZUnimodalityProof
open Polynomial
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Maximum number of pairwise vertex-disjoint edges. -/
def matchingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (G.edgeFinset.powerset.filter (fun (E : Finset (Sym2 V)) => (E : Set (Sym2 V)).Pairwise
    (fun e f => Disjoint e.toFinset f.toFinset))).sup Finset.card

def binomialMixture (P : ℕ[X]) (s : ℝ) (k : ℕ) : ℝ :=
  let t := 1+s
  let q := s/t
  ∑ j ∈ P.support, (P.coeff j : ℝ)*t^j/Z t P *
    (j.choose k : ℝ)*q^k*(1-q)^(j-k)

theorem thinning_identity (P : ℕ[X]) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    binomialMixture P s k = ((P.comp (X+1)).coeff k : ℝ)*s^k/Z (1+s) P := by
  unfold binomialMixture
  rw [ZZUnimodality.coeff_shift]
  push_cast
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : k ≤ j
  · let t := 1+s
    have tp : 0 < t := by dsimp [t]; linarith
    have eq : 1-s/t=1/t := by field_simp; dsimp [t]; ring
    have pow : t^j=t^k*t^(j-k) := by rw [← pow_add,Nat.add_sub_of_le hj]
    change (P.coeff j : ℝ)*t^j/Z t P*(j.choose k : ℝ)*(s/t)^k*(1-s/t)^(j-k) = _
    rw [eq,pow,div_pow,one_div,inv_pow]
    by_cases zp : Z t P=0
    · change _ = _ / Z t P; simp [zp]
    · change _ = _ / Z t P; field_simp
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

/-- Inputs from Li–Vallier–Zhang (arXiv:2610.07943v1), specialized to the finite
forest `G`. Proposition 2.3(b) supplies the coefficient ratio order, written in
cross-product form with the matching size bound. Theorem 3.9 counts all connected
components, including isolated vertices. Theorem 5.6 is used for the zero-offset
mixture with binomial size equal to the independent-set size in this same forest.
The 55 activity intervals in `lvzRows` come from Part 1 of the authors' supplement
`twin_v2.2_data.txt` (revision `9f4f1ecfc439fdf43f8cfad0e888e54fe778d428`). -/
structure LVZBridgeHypotheses {V : Type*} [Fintype V] (G : SimpleGraph V)
    (_ac : G.IsAcyclic) : Prop where
  proposition23b :
    let n := Fintype.card V
    let ν := matchingNumber G
    let P := ZZUnimodality.indepPoly G
    let D := matchingPoly ν (n-2*ν)
    2*ν ≤ n ∧ ∀ i j, i ≤ j → P.coeff j*D.coeff i ≤ P.coeff i*D.coeff j
  theorem39 :
    (Fintype.card V : ℝ)/2-(matchingNumber G : ℝ)/3+(Nat.card G.ConnectedComponent : ℝ)/7 ≤
      mean (7/3) (ZZUnimodality.indepPoly G)
  theorem56 : ∀ (s : ℝ) (i : ℕ),
    let P := ZZUnimodality.indepPoly G
    1/3 ≤ s → s ≤ 7/3 → 0 < Z (1+s) P →
    s/(1+s)*mean (1+s) P = (i+1 : ℕ) →
    (∀ r ∈ lvzRows, (r.lo:ℝ) ≤ s → s ≤ (r.hi:ℝ) → RowMoments r P s) →
    let q := s/(1+s)
    ¬ ((1-q)*binomialMixture P s (i+1) ≤ q*binomialMixture P s i ∧
      q*binomialMixture P s (i+1) ≤ (1-q)*binomialMixture P s (i+2))

private theorem no_valley {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ac : G.IsAcyclic} (lvz : LVZBridgeHypotheses G ac) (box : BoxCertificateHolds)
    (F : RForest) (poly : forestPoly F = ZZUnimodality.indepPoly G)
    {s : ℝ} {i : ℕ} (hs : 1/3 ≤ s) (hs' : s ≤ 7/3) (hi : 4 ≤ i+1)
    (tune : markedMean F s = (i+1 : ℕ)) :
    let b := ((forestPoly F).comp (X+1)).coeff
    b (i+1) ≤ b i → b (i+2) ≤ b (i+1) := by
  let P := forestPoly F
  let b := (P.comp (X+1)).coeff
  let t := 1+s
  have sp : 0 < s := by linarith
  have tp : 0 < t := by dsimp [t]; linarith
  have zp : 0 < Z t P := forest_partition_pos tp F
  have mixture := lvz.theorem56 s i
  rw [← poly] at mixture
  have exclude := mixture hs hs' zp tune (row_moments box F hs hs' hi tune)
  change b (i+1) ≤ b i → b (i+2) ≤ b (i+1)
  intro left
  by_contra! right
  apply exclude
  simp only [thinning_identity _ sp]
  have eq : 1-s/t=1/t := by field_simp; dsimp [t]; ring
  change (1-s/t)*(b (i+1)*s^(i+1)/Z t P) ≤ s/t*(b i*s^i/Z t P) ∧
    s/t*(b (i+1)*s^(i+1)/Z t P) ≤ (1-s/t)*(b (i+2)*s^(i+2)/Z t P)
  rw [eq, pow_succ s i, pow_succ s (i+1),pow_succ s i]
  have l : (b (i+1):ℝ) ≤ (b i:ℝ) := by exact_mod_cast left
  have r : (b (i+1):ℝ) ≤ (b (i+2):ℝ) := by exact_mod_cast right.le
  constructor
  · field_simp; linarith only [l]
  · field_simp; linarith only [r]

private theorem window_unimodal (P : ℕ[X]) (lo : ℕ)
    (pre : ∀ k < lo, P.coeff k ≤ P.coeff (k+1))
    (step : ∀ i, lo ≤ i → P.coeff (i+1) ≤ P.coeff i → P.coeff (i+2) ≤ P.coeff (i+1)) :
    WeaklyUnimodal P := by
  classical
  have ex : ∃ i, lo ≤ i ∧ P.coeff (i+1) ≤ P.coeff i := by
    refine ⟨max lo P.natDegree,le_max_left ..,?_⟩
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < max lo P.natDegree+1)]
    exact Nat.zero_le _
  obtain ⟨lb,base⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, ?_, ?_⟩
  · intro i hi
    rcases lt_or_ge i lo with h|h
    · exact pre i h
    · exact le_of_not_ge (fun e => Nat.find_min ex hi ⟨h,e⟩)
  · intro i he
    induction i, he using Nat.le_induction with
    | base => exact base
    | succ i hi ih => exact step i (lb.trans hi) ih

theorem forest_shift_unimodal {V : Type*} [Fintype V] (G : SimpleGraph V) (ac : G.IsAcyclic)
    (lvz : LVZBridgeHypotheses G ac) (box : BoxCertificateHolds) :
    WeaklyUnimodal ((ZZUnimodality.indepPoly G).comp (X+1)) := by
  let n := Fintype.card V
  let ν := matchingNumber G
  by_cases small : n ≤ 24
  · exact small_graph_unimodal G small
  obtain ⟨F,ord,poly⟩ := forest_representation G ac
  obtain ⟨size,rat⟩ := lvz.proposition23b
  let lo := (n+3)/7
  apply window_unimodal _ lo
  · intro i hi
    rw [← poly]
    exact forest_increasing_prefix F (ord ▸ hi)
  · intro i hi decrease
    by_cases tail : 6*ν+5*(n-2*ν) ≤ 15*(i+1)
    · exact dominated_tail _ ν _ _ rat tail
    · have upper : ((i+1:ℕ):ℝ) < (n:ℝ)/3-4*(ν:ℝ)/15 := by
        have g : 15*(i+1)+4*ν < 5*n := by change 2*ν ≤ n at size; omega
        have h : (15:ℝ)*(i+1)+4*ν < 5*n := by exact_mod_cast g
        push_cast; linarith
      have occ := lvz.theorem39
      rw [← poly] at occ
      obtain ⟨s,hs,tune⟩ := tune_mean F ord (show (n+3)/7 < i+1 by omega) upper (by
        have nn : (0:ℝ) ≤ Nat.card G.ConnectedComponent := by positivity
        dsimp [n,ν]; linarith only [occ,nn])
      rw [← poly] at decrease ⊢
      exact no_valley lvz box F poly hs.1 hs.2 (by dsimp [lo] at hi; omega) tune decrease

theorem catacondensed_unimodal {H : Finset ZZUnimodality.Cell}
    (tree : ZZUnimodality.IsCatacondensedTree H) (alt : ZZUnimodality.AlternatingSides H)
    (lvz : LVZBridgeHypotheses (ZZUnimodality.dualGraph H) tree.dual_isTree.isAcyclic) (box : BoxCertificateHolds) :
    WeaklyUnimodal (ZZUnimodality.zzPoly H) := by
  rw [ZZUnimodality.zzPoly_eq_indepPoly_shift tree alt]
  exact forest_shift_unimodal _ tree.dual_isTree.isAcyclic lvz box

theorem small_catacondensed_unimodal {H : Finset ZZUnimodality.Cell}
    (tree : ZZUnimodality.IsCatacondensedTree H) (alt : ZZUnimodality.AlternatingSides H)
    (small : H.card ≤ 24) : WeaklyUnimodal (ZZUnimodality.zzPoly H) := by
  rw [ZZUnimodality.zzPoly_eq_indepPoly_shift tree alt]
  exact small_graph_unimodal _ (by simpa using small)

theorem comb_unimodal (k : ℕ)
    (lvz : LVZBridgeHypotheses (ZZUnimodality.dualGraph (ZZUnimodality.combSystem k))
      (ZZUnimodality.combSystem_catacondensed k).dual_isTree.isAcyclic)
    (box : BoxCertificateHolds) : WeaklyUnimodal (ZZUnimodality.zzPoly (ZZUnimodality.combSystem k)) :=
  catacondensed_unimodal (ZZUnimodality.combSystem_catacondensed k) (ZZUnimodality.combSystem_alternating k) lvz box

theorem sellitto_C52_unimodal
    (lvz : LVZBridgeHypotheses (ZZUnimodality.dualGraph sellittoC52)
      sellitto_geometry.2.1.dual_isTree.isAcyclic)
    (box : BoxCertificateHolds) : WeaklyUnimodal (ZZUnimodality.zzPoly sellittoC52) :=
  catacondensed_unimodal sellitto_geometry.2.1 sellitto_geometry.2.2 lvz box

end
end ZZUnimodalityProof
