import Conjectures.ZZUnimodality.BlockGraph.CatacondensedGrammar
import Conjectures.ZZUnimodality.HexagonalSystems.CatacondensedBijection
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace ZZBlockGraph
open ZZUnimodality Polynomial

/-- The six lattice coordinates of the weighted-forest obstruction. -/
def hex6Counterexample : Finset Cell :=
  {(1,1), (0,1), (0,0), (1,-2), (-1,-1), (0,-1)}

private instance (a b : Cell) : Decidable (Adj a b) := by unfold Adj; infer_instance

private theorem attachAt {H : Finset Cell} (tree : IsCatacondensedTree H) (b a : Cell)
    (fresh : b ∉ H) (mem : a ∈ H) (adj : Adj b a)
    (only : ∀ c ∈ H, Adj b c → c = a) : IsCatacondensedTree (insert b H) :=
  tree.attach b fresh ⟨a, ⟨mem, adj⟩, fun c h => only c h.1 h.2⟩

theorem hex6_catacondensed : IsCatacondensedTree hex6Counterexample := by
  unfold hex6Counterexample
  apply attachAt _ _ (0,1) <;> try decide
  apply attachAt _ _ (0,0) <;> try decide
  apply attachAt _ _ (0,-1) <;> try decide
  apply attachAt _ _ (0,-1) <;> try decide
  apply attachAt _ _ (0,-1) <;> try decide
  exact .single _

theorem hex6_benzenoid : IsBenzenoid hex6Counterexample :=
  hex6_catacondensed.isBenzenoid

noncomputable def weightedIndepPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℕ+) : ℕ[X] :=
  ∑ s ∈ independentSets G, monomial s.card (∏ v ∈ s, (w v : ℕ))

private noncomputable def setsOfSize {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) : Finset (Finset V) := by
  classical exact (Finset.univ.powersetCard k).filter fun s => G.IsIndepSet s

private theorem mem_setsOfSize {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : Finset V} {k : ℕ} : s ∈ setsOfSize G k ↔ s.card = k ∧ G.IsIndepSet s := by
  classical simp [setsOfSize]

private theorem coeff_weighted {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ+)
    (k : ℕ) : (weightedIndepPoly G w).coeff k =
      ∑ s ∈ setsOfSize G k, ∏ v ∈ s, (w v : ℕ) := by
  classical
  rw [weightedIndepPoly, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp [independentSets, mem_setsOfSize, SimpleGraph.IsIndepSet, and_comm, eq_comm]

theorem coeff_one_weightedIndepPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℕ+) : (weightedIndepPoly G w).coeff 1 = ∑ v, (w v : ℕ) := by
  classical
  rw [coeff_weighted]
  have eq : setsOfSize G 1 = Finset.univ.powersetCard 1 := by
    ext s
    simp only [mem_setsOfSize, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨And.left, fun hc => ⟨hc, ?_⟩⟩
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hc
    simp [SimpleGraph.IsIndepSet]
  rw [eq, Finset.powersetCard_one]
  simp

noncomputable def hex6Raw : ℕ[X] := 1 + 6*X + 9*X^2 + 5*X^3 + X^4

theorem hex6Raw_shift : hex6Raw.comp (X+1) = 22 + 43*X + 30*X^2 + 9*X^3 + X^4 := by
  simp [hex6Raw, add_comp, mul_comp, pow_comp]
  ring

private theorem forest_pairs {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (forest : G.IsAcyclic) :
    (Fintype.card V).choose 2 + 1 ≤ (setsOfSize G 2).card + Fintype.card V := by
  classical
  obtain ⟨T,hgt,_,ht⟩ := (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
    (show G ≤ ⊤ from le_top) forest
  have ec := ht.card_edgeFinset
  have le := Finset.card_le_card (SimpleGraph.edgeFinset_mono hgt)
  have sub : (Finset.univ : Finset V).powersetCard 2 ⊆
      setsOfSize G 2 ∪ G.edgeFinset.image Sym2.toFinset := by
    intro s hs
    have hc := (Finset.mem_powersetCard.mp hs).2
    by_cases hi : G.IsIndepSet s
    · exact Finset.mem_union_left _ (mem_setsOfSize.mpr ⟨hc,hi⟩)
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have ab : G.Adj a b := by
      by_contra hn
      apply hi
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind [G.adj_symm]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s(a,b),
      SimpleGraph.mem_edgeFinset.mpr ab, Sym2.toFinset_mk_eq⟩)
  have total := Finset.card_le_card sub
  rw [Finset.card_powersetCard, Finset.card_univ] at total
  have unionBound := Finset.card_union_le (setsOfSize G 2) (G.edgeFinset.image Sym2.toFinset)
  have imageBound := Finset.card_image_le (s := G.edgeFinset) (f := Sym2.toFinset)
  omega

/-- Positive integer activities on any finite forest cannot realize the six-cell polynomial. -/
theorem no_positive_weighted_forest_for_hex6 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (forest : G.IsAcyclic) (w : V → ℕ+) : weightedIndepPoly G w ≠ hex6Raw := by
  classical
  intro eq
  have coeffs (k : ℕ) := congrArg (fun p : ℕ[X] => p.coeff k) eq
  have hc1 := coeffs 1
  have hc2 := coeffs 2
  have hc4 := coeffs 4
  change (weightedIndepPoly G w).coeff 1 = _ at hc1
  change (weightedIndepPoly G w).coeff 2 = _ at hc2
  change (weightedIndepPoly G w).coeff 4 = _ at hc4
  rw [coeff_one_weightedIndepPoly] at hc1
  rw [coeff_weighted] at hc2 hc4
  norm_num [hex6Raw, coeff_add, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul] at hc1 hc2 hc4
  let wt (s : Finset V) := ∏ v ∈ s, (w v : ℕ)
  have pos (s : Finset V) : 0 < wt s := Finset.prod_pos fun v _ => (w v).property
  obtain ⟨s, hs⟩ : (setsOfSize G 4).Nonempty := by
    by_contra! he
    simp [he] at hc4
  have hle : wt s ≤ 1 := hc4 ▸ Finset.single_le_sum (f := wt) (fun _ _ => Nat.zero_le _) hs
  have hone : wt s = 1 := by have := pos s; omega
  have unit := (Finset.prod_eq_one_iff_of_one_le (s := s) (f := fun v => (w v : ℕ))
    (fun v _ => (w v).property)).mp hone
  obtain ⟨size, ind⟩ := mem_setsOfSize.mp hs
  have inside : ∑ v ∈ s, (w v : ℕ) = 4 := by
    calc
      _ = ∑ _v ∈ s, 1 := Finset.sum_congr rfl unit
      _ = 4 := by simp [size]
  have outside : ∑ v ∈ sᶜ, (w v : ℕ) = 2 := by
    have := Finset.sum_add_sum_compl s (fun v => (w v : ℕ))
    omega
  by_cases allUnit : ∀ v, (w v : ℕ) = 1
  · simp [allUnit] at hc1 hc2
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have b := forest_pairs G forest
    rw [hc1, hc2] at b
    exact (by decide : ¬(Nat.choose 6 2 + 1 ≤ 9 + 6)) b
  · obtain ⟨a,ha⟩ := not_forall.mp allUnit
    have hac : a ∈ sᶜ := Finset.mem_compl.mpr fun h => ha (unit a h)
    have split := Finset.add_sum_erase sᶜ (fun v => (w v : ℕ)) hac
    have aw := (w a).property
    have aBound : (w a : ℕ) ≤ 2 := outside ▸ Finset.single_le_sum (f := fun v => (w v : ℕ)) (fun _ _ => Nat.zero_le _) hac
    have weightA : (w a : ℕ) = 2 := le_antisymm aBound (lt_of_le_of_ne aw (Ne.symm ha))
    have rest : ∑ v ∈ sᶜ.erase a, (w v : ℕ) = 0 := by omega
    have other {v : V} (h : v ≠ a) : v ∈ s := by
      by_contra hv
      have hv' : v ∈ sᶜ.erase a := Finset.mem_erase.mpr ⟨h, Finset.mem_compl.mpr hv⟩
      have bound := Finset.single_le_sum (f := fun v => (w v : ℕ)) (fun _ _ => Nat.zero_le _) hv'
      have p := (w v).property
      rw [rest] at bound
      exact (Nat.not_lt_zero _) (lt_of_lt_of_le p bound)
    let pairs := setsOfSize G 2
    have excl : pairs.filter (fun t => a ∉ t) = s.powersetCard 2 := by
      ext t
      simp only [pairs, Finset.mem_filter, mem_setsOfSize, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hcard,_⟩,h⟩
        exact ⟨fun v hv => other fun e => h (e ▸ hv), hcard⟩
      · rintro ⟨hsub,hcard⟩
        exact ⟨⟨hcard,ind.mono (by exact_mod_cast hsub)⟩,
          fun h => (Finset.mem_compl.mp hac) (hsub h)⟩
    have exclSum : ∑ t ∈ s.powersetCard 2, wt t = 6 := by
      calc
        _ = ∑ _t ∈ s.powersetCard 2, 1 := Finset.sum_congr rfl fun t ht =>
          Finset.prod_eq_one fun v hv => unit v ((Finset.mem_powersetCard.mp ht).1 hv)
        _ = 6 := by simp [Finset.card_powersetCard, size]; decide
    have dvd : 2 ∣ ∑ t ∈ pairs.filter (fun t => ¬a ∉ t), wt t :=
      Finset.dvd_sum fun t ht => by
        have hat : a ∈ t := not_not.mp (Finset.mem_filter.mp ht).2
        exact weightA ▸ Finset.dvd_prod_of_mem (fun v => (w v : ℕ)) hat
    have splitPairs := Finset.sum_filter_add_sum_filter_not pairs (fun t => a ∉ t) wt
    rw [excl, exclSum] at splitPairs
    change ∑ t ∈ pairs, wt t = 9 at hc2
    omega


private def hex6Vertices : List Vertex := [(-2, 2), (-2, 3), (-1, -3), (-1, -2), (-1, 0), (-1, 1), (-1, 3), (-1, 4), (0, -4), (0, -2), (0, -1), (0, 1), (0, 2), (0, 4), (1, -4), (1, -3), (1, -1), (1, 0), (1, 2), (1, 3), (2, -3), (2, -2), (3, -4), (3, -2), (4, -4), (4, -3)]

private def hex6Covers := coversOn hex6Counterexample (verts hex6Counterexample)
  (edges hex6Counterexample) hex6Vertices

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hex6_census :
    hex6Covers.val.map (fun p => p.1.card) =
      Multiset.replicate 22 0 + Multiset.replicate 43 1 + Multiset.replicate 30 2 +
      Multiset.replicate 9 3 + Multiset.replicate 1 4 := by
  decide +kernel

theorem hex6_zzPoly : zzPoly hex6Counterexample = 22 + 43*X + 30*X^2 + 9*X^3 + X^4 := by
  have sub : verts hex6Counterexample ⊆ hex6Vertices.toFinset := by
    decide +kernel
  rw [zzPoly, clarCovers_eq_coversOn _ hex6Vertices sub, Finset.sum_eq_multiset_sum]
  change (hex6Covers.val.map ((fun k : ℕ => (X : ℕ[X]) ^ k) ∘ (fun p => p.1.card))).sum = _
  rw [← Multiset.map_map, hex6_census]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]
  ring

end ZZBlockGraph
