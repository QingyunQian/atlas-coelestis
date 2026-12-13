import Conjectures.ZZUnimodality.Catacondensed.CliqueTail

namespace ZZCatacondensedUnimod
noncomputable section
open Finset

def weight (n : ℕ) : ℝ := n/(1+2*(n:ℝ))
def price {V : Type*} (ds : List (Finset V)) := (ds.map (fun d => weight d.card)).sum

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem part_subset {G : SimpleGraph V} {R ds} (p : CliquePartition G ds R)
    {C : Finset V} (hc : C ∈ ds) : C ⊆ R := by
  induction p with
  | nil => contradiction
  | cons D _ _ _ ih =>
    rcases List.mem_cons.mp hc with rfl|h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

theorem price_finset {G : SimpleGraph V} {R ds} (p : CliquePartition G ds R) :
    price ds = ∑ C ∈ ds.toFinset, weight C.card := by
  induction p with
  | nil => simp [price]
  | @cons ds R D _ dis tail ih =>
    simp only [price,List.map_cons,List.sum_cons,List.toFinset_cons] at ih ⊢
    by_cases h : D ∈ ds
    · have ee : D = ∅ := dis.eq_bot_of_le (part_subset tail h)
      simp [ee,weight] at h ⊢
      simpa [price,weight,Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)] using ih
    · simp [h,ih]

theorem clique_partition_exists (G : SimpleGraph V) (R : Finset V) :
    ∃ ds, CliquePartition G ds R := by
  induction R using Finset.induction_on with
  | empty => exact ⟨[],.nil⟩
  | @insert x R hx ih =>
    obtain ⟨ds,h⟩ := ih
    have cl : G.IsClique ↑({x} : Finset V) := by simp
    exact ⟨{x}::ds,by simpa using CliquePartition.cons {x} cl (by simpa using hx : Disjoint {x} R) h⟩

theorem cheapest_partition [Fintype V] (G : SimpleGraph V) (R : Finset V) :
    ∃ ds, CliquePartition G ds R ∧ ∀ es, CliquePartition G es R → price ds ≤ price es := by
  classical
  let families := (univ : Finset (Finset (Finset V))).filter (fun f =>
    ∃ ds, CliquePartition G ds R ∧ ds.toFinset = f)
  have mem (ds) (h : CliquePartition G ds R) : ds.toFinset ∈ families := by
    exact mem_filter.mpr ⟨mem_univ _,ds,h,rfl⟩
  obtain ⟨ds,h⟩ := clique_partition_exists G R
  obtain ⟨f,hf,hmin⟩ := families.exists_min_image (fun f => ∑ C ∈ f, weight C.card) ⟨_,mem ds h⟩
  obtain ⟨xs,hx,rfl⟩ := (mem_filter.mp hf).2
  exact ⟨xs,hx,fun es he => by rw [price_finset hx,price_finset he]; exact hmin _ (mem es he)⟩

def minCost [Fintype V] (G : SimpleGraph V) (R : Finset V) :=
  price (cheapest_partition G R).choose

theorem minCost_attained [Fintype V] (G : SimpleGraph V) (R : Finset V) :
    ∃ ds, CliquePartition G ds R ∧ price ds = minCost G R :=
  ⟨_,(cheapest_partition G R).choose_spec.1,rfl⟩

theorem minCost_le [Fintype V] {G : SimpleGraph V} {R ds}
    (p : CliquePartition G ds R) : minCost G R ≤ price ds :=
  (cheapest_partition G R).choose_spec.2 _ p

private theorem append_partition {G : SimpleGraph V} {R S ds es}
    (p : CliquePartition G ds R) (q : CliquePartition G es S) (d : Disjoint R S) :
    CliquePartition G (ds++es) (R∪S) := by
  induction p with
  | nil => simpa using q
  | cons C cl dis _ ih =>
    rw [union_assoc]
    exact .cons _ cl (Finset.disjoint_union_right.mpr ⟨dis,(Finset.disjoint_union_left.mp d).1⟩)
      (ih (Finset.disjoint_union_left.mp d).2)

theorem minCost_union_le [Fintype V] (G : SimpleGraph V) {R S : Finset V}
    (d : Disjoint R S) : minCost G (R∪S) ≤ minCost G R+minCost G S := by
  obtain ⟨ds,h,eq⟩ := minCost_attained G R
  obtain ⟨es,k,ee⟩ := minCost_attained G S
  simpa [← eq,← ee,price] using minCost_le (append_partition h k d)

theorem minCost_clique_le [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (cl : G.IsClique ↑D) : minCost G D ≤ weight D.card := by
  have part : CliquePartition G [D] D := by
    simpa using CliquePartition.cons D cl (Finset.disjoint_empty_right D) (.nil (G := G))
  simpa [price] using minCost_le part

theorem minCost_map_le [Fintype V] [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W}
    (e : V ↪ W) (edge : ∀ {x y}, G.Adj x y → K.Adj (e x) (e y)) (R : Finset V) :
    minCost K (R.map e) ≤ minCost G R := by
  obtain ⟨ds,h,eq⟩ := minCost_attained G R
  have mapPart : CliquePartition K (ds.map (Finset.map e)) (R.map e) := by
    clear eq
    induction h with
    | nil => simpa using (CliquePartition.nil (G := K))
    | cons D cl dis _ ih =>
      rw [Finset.map_union]
      refine .cons _ ?_ ((Finset.disjoint_map e).mpr dis) ih
      intro x hx y hy ne
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
      exact edge (cl hu hv (fun h => ne (congrArg e h)))
  simpa [← eq,price,List.map_map,Function.comp_def] using minCost_le mapPart

theorem minCost_map [Fintype V] [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W}
    (e : V ↪ W) (edge : ∀ x y, K.Adj (e x) (e y) ↔ G.Adj x y) (R : Finset V) :
    minCost K (R.map e) = minCost G R := by
  apply le_antisymm (minCost_map_le e (fun h => (edge ..).mpr h) R)
  classical
  let pre (T : Finset W) := univ.filter (fun x => e x ∈ T)
  have split {T : Finset W} {ds} (p : CliquePartition K ds T) (sub : T ⊆ univ.map e) :
      ∃ es, CliquePartition G es (pre T) ∧ price es = price ds := by
    induction p with
    | nil => exact ⟨[], by simpa [pre] using (CliquePartition.nil (G := G)),rfl⟩
    | @cons ds T D cl dis tail ih =>
      obtain ⟨es,he,eq⟩ := ih ((subset_union_right).trans sub)
      have c : G.IsClique ↑(pre D) := by
        intro a ha b hb ne
        exact (edge ..).mp (cl (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun h => ne (e.injective h)))
      have di : Disjoint (pre D) (pre T) := Finset.disjoint_left.mpr fun x hx hy =>
        Finset.disjoint_left.mp dis (mem_filter.mp hx).2 (mem_filter.mp hy).2
      have card : (pre D).map e = D := by
        ext w; constructor
        · intro hw; obtain ⟨x,h,rfl⟩ := mem_map.mp hw; exact (mem_filter.mp h).2
        · intro hw; obtain ⟨x,_,rfl⟩ := mem_map.mp (sub (mem_union_left _ hw))
          exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
      have cp : (pre D).card = D.card := by simpa only [card_map] using congrArg Finset.card card
      exact ⟨pre D::es,by simpa [pre,Finset.filter_or] using CliquePartition.cons (pre D) c di he,
        by simpa [price,cp] using congrArg (weight D.card + ·) eq⟩
  obtain ⟨ds,part,eq⟩ := minCost_attained K (R.map e)
  obtain ⟨es,pp,ee⟩ := split part (map_subset_map.mpr (subset_univ _))
  have rr : pre (R.map e) = R := by ext; simp [pre]
  rw [rr] at pp
  exact (minCost_le pp).trans_eq (ee.trans eq)

theorem minCost_separated [Fintype V] (G : SimpleGraph V) {R S : Finset V}
    (d : Disjoint R S) (no : ∀ x ∈ R, ∀ y ∈ S, ¬G.Adj x y) :
    minCost G (R∪S) = minCost G R+minCost G S := by
  apply le_antisymm (minCost_union_le G d)
  have split {ds T} (p : CliquePartition G ds T) :
      minCost G (T∩R)+minCost G (T∩S) ≤ price ds := by
    induction p with
    | nil =>
      have z : minCost G ∅ ≤ 0 := minCost_le (CliquePartition.nil (G := G))
      simpa [price] using add_le_add z z
    | @cons ds T D cl dis tail ih =>
      have bound (B : Finset V) :
          minCost G ((D∪T)∩B) ≤ weight (D∩B).card+minCost G (T∩B) := by
        rw [union_inter_distrib_right]
        exact (minCost_union_le G (dis.mono inter_subset_left inter_subset_left)).trans
          (add_le_add_left (minCost_clique_le (D := D∩B) (cl.subset (by exact inter_subset_left))) _)
      have empty : D∩R = ∅ ∨ D∩S = ∅ := by
        by_contra! bad
        obtain ⟨x,hx⟩ := bad.1
        obtain ⟨y,hy⟩ := bad.2
        obtain ⟨xd,xr⟩ := mem_inter.mp hx
        obtain ⟨yd,ys⟩ := mem_inter.mp hy
        exact no x xr y ys (cl xd yd (fun e => Finset.disjoint_left.mp d xr (e ▸ ys)))
      have wmono {i j : ℕ} (h : i ≤ j) : weight i ≤ weight j := by
        unfold weight; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have co : (i:ℝ) ≤ j := by exact_mod_cast h
        linarith
      have cost : weight (D∩R).card+weight (D∩S).card ≤ weight D.card := by
        rcases empty with h|h <;> rw [h] <;> simpa [weight] using
          (wmono (card_le_card (inter_subset_left (s₂ := _))) )
      change _ ≤ weight D.card+price ds
      linarith only [bound R,bound S,ih,cost]
  obtain ⟨ds,p,eq⟩ := minCost_attained G (R∪S)
  simpa [eq] using split p

end
end ZZCatacondensedUnimod
