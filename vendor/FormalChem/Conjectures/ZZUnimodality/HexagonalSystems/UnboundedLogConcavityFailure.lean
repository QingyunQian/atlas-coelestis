import Conjectures.ZZUnimodality.HexagonalSystems.CatacondensedBijection
import Conjectures.ZZUnimodality.HexagonalSystems.RightHalfMonotone
import Mathlib.Algebra.Polynomial.Reverse

namespace ZZUnimodality
open Polynomial

/-- A base, its two tooth cells, then the three joints leading to the next base. -/
private def armCell (n : ℕ) : Cell :=
  let j : ℤ := ↑(n / 6)
  let offset : Cell := match n % 6 with
    | 0 => (1,0) | 1 => (2,-1) | 2 => (3,-1)
    | 3 => (1,1) | 4 => (2,1) | _ => (2,2)
  (2*j + offset.1, 2*j + offset.2)

private def rot (p : Cell) : Cell := (-p.1-p.2,p.1)

private def rotated (r : ℕ) (p : Cell) : Cell :=
  match r % 3 with | 0 => p | 1 => rot p | _ => rot (rot p)

/-- After the central cell, interleave the three rotations of the rooted arm. -/
private def combCell : ℕ → Cell
  | 0 => (0,0)
  | n+1 => rotated n (armCell (n/3))

def combSystem (k : ℕ) : Finset Cell :=
  (Finset.range (18*k+4)).image combCell

private theorem armCases (n : ℕ) :
    let j : ℤ := ↑(n/6)
    (n%6 = 0 ∧ armCell n = (2*j+1, 2*j)) ∨
    (n%6 = 1 ∧ armCell n = (2*j+2, 2*j-1)) ∨
    (n%6 = 2 ∧ armCell n = (2*j+3, 2*j-1)) ∨
    (n%6 = 3 ∧ armCell n = (2*j+1, 2*j+1)) ∨
    (n%6 = 4 ∧ armCell n = (2*j+2, 2*j+1)) ∨
    (n%6 = 5 ∧ armCell n = (2*j+2, 2*j+2)) := by
  have h := Nat.mod_lt n (by decide : 0 < 6)
  interval_cases e : n%6 <;> simp [armCell,e] <;> omega

private theorem arm_inj (m n : ℕ) (h : armCell m = armCell n) : m = n := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  rcases armCases m with ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ <;>
    rcases armCases n with ⟨_,hn⟩ | ⟨_,hn⟩ | ⟨_,hn⟩ | ⟨_,hn⟩ | ⟨_,hn⟩ | ⟨_,hn⟩ <;>
    simp only [hm,hn] at hx hy <;> omega

private def armParent (n : ℕ) := if n%6 = 3 then n-3 else n-1

private theorem arm_adj {m n : ℕ} (hlt : m < n) :
    Adj (armCell m) (armCell n) ↔ m = armParent n := by
  rw [adj_iff_bounds]
  have hne : armCell m ≠ armCell n := fun e => (arm_inj _ _ e).not_lt hlt
  rw [and_iff_right hne]
  unfold armParent
  rcases armCases m with ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ <;>
    rcases armCases n with ⟨e,hn⟩ | ⟨e,hn⟩ | ⟨e,hn⟩ | ⟨e,hn⟩ | ⟨e,hn⟩ | ⟨e,hn⟩ <;>
    simp [hm,hn,e] <;> omega

private theorem arm_sector (n : ℕ) :
    1 ≤ (armCell n).1 ∧ 1 ≤ (armCell n).1 + (armCell n).2 := by
  rcases armCases n with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;>
    rw [h] <;> dsimp <;> omega

private theorem rotated_cases (r : ℕ) (p : Cell) :
    (r%3 = 0 ∧ rotated r p = p) ∨
    (r%3 = 1 ∧ rotated r p = (-p.1-p.2,p.1)) ∨
    (r%3 = 2 ∧ rotated r p = (p.2,-p.1-p.2)) := by
  have h := Nat.mod_lt r (by decide : 0 < 3)
  interval_cases e : r%3 <;> simp [rotated,rot,e]

private theorem rotated_inj {m n : ℕ} (h : combCell (m+1) = combCell (n+1)) :
    m = n := by
  have hm := arm_sector (m/3)
  have hn := arm_sector (n/3)
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [combCell] at hx hy
  rcases rotated_cases m (armCell (m/3)) with ⟨_,em⟩ | ⟨_,em⟩ | ⟨_,em⟩ <;>
    rcases rotated_cases n (armCell (n/3)) with ⟨_,en⟩ | ⟨_,en⟩ | ⟨_,en⟩ <;>
    rw [em,en] at hx hy <;> (try dsimp only at hx hy) <;>
    first | omega | (have hq := arm_inj (m/3) (n/3) (Prod.ext (by omega) (by omega)); omega)

private theorem rotated_ne_zero (n : ℕ) : combCell (n+1) ≠ (0,0) := by
  have hn := arm_sector (n/3)
  rcases rotated_cases n (armCell (n/3)) with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;>
    simp only [combCell,e,ne_eq,Prod.ext_iff] <;> omega

private theorem combCell_injective : Function.Injective combCell := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact (rotated_ne_zero _ h.symm).elim
  · exact (rotated_ne_zero _ h).elim
  · exact congrArg Nat.succ (rotated_inj h)

theorem combSystem_card (k : ℕ) : (combSystem k).card = 18*k+4 := by
  simp [combSystem, Finset.card_image_of_injective _ combCell_injective]

private theorem center_adj (n : ℕ) : Adj (0,0) (combCell (n+1)) ↔ n/3 = 0 := by
  have hsec := arm_sector (n/3)
  have hne := (rotated_ne_zero n).symm
  rw [adj_iff_bounds, and_iff_right hne]
  simp only [combCell]
  rcases rotated_cases n (armCell (n/3)) with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;>
    rw [e] <;>
    rcases armCases (n/3) with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;>
    rw [h] <;> dsimp only <;> omega

private theorem older_adj {m n : ℕ} (hlt : m < n) :
    Adj (combCell (m+1)) (combCell (n+1)) ↔
      m%3 = n%3 ∧ m/3 = armParent (n/3) := by
  have hm := arm_sector (m/3)
  have hn := arm_sector (n/3)
  have hne : combCell (m+1) ≠ combCell (n+1) := fun e => (rotated_inj e).not_lt hlt
  by_cases he : m%3 = n%3
  · have hd : m/3 < n/3 := by omega
    have hn' : armCell (m/3) ≠ armCell (n/3) := fun e => (arm_inj _ _ e).not_lt hd
    rw [and_iff_right he, ← arm_adj hd, adj_iff_bounds, and_iff_right hne,
      adj_iff_bounds, and_iff_right hn']
    simp only [combCell]
    rcases rotated_cases m (armCell (m/3)) with ⟨_,em⟩ | ⟨_,em⟩ | ⟨_,em⟩ <;>
      rcases rotated_cases n (armCell (n/3)) with ⟨_,en⟩ | ⟨_,en⟩ | ⟨_,en⟩ <;>
      rw [em,en] <;> dsimp only <;> omega
  · simp only [he,false_and,iff_false,adj_iff_bounds,combCell]
    rcases rotated_cases m (armCell (m/3)) with ⟨_,em⟩ | ⟨_,em⟩ | ⟨_,em⟩ <;>
      rcases rotated_cases n (armCell (n/3)) with ⟨_,en⟩ | ⟨_,en⟩ | ⟨_,en⟩ <;>
      rw [em,en] <;> (try dsimp only) <;> omega

private theorem older_neighbor (n : ℕ) :
    ∃! i, i < n+1 ∧ Adj (combCell (n+1)) (combCell i) := by
  by_cases hz : n/3 = 0
  · refine ⟨0, ⟨by omega, adj_symm ((center_adj n).mpr hz)⟩, ?_⟩
    rintro (_ | m) ⟨hlt,ha⟩
    · rfl
    · have he := ((older_adj (show m < n by omega)).mp (adj_symm ha)).1
      omega
  · let p := 3 * armParent (n/3) + n%3
    have hp : armParent (n/3) < n/3 := by unfold armParent; split <;> omega
    have hlt : p < n := by dsimp [p]; omega
    have he : p%3 = n%3 ∧ p/3 = armParent (n/3) := by dsimp [p]; omega
    refine ⟨p+1, ⟨by omega, adj_symm ((older_adj hlt).mpr he)⟩, ?_⟩
    rintro (_ | m) ⟨h,ha⟩
    · exact (hz ((center_adj n).mp (adj_symm ha))).elim
    · have he' := (older_adj (show m < n by omega)).mp (adj_symm ha)
      omega

private theorem prefix_tree (n : ℕ) :
    IsCatacondensedTree ((Finset.range (n+1)).image combCell) := by
  induction n with
  | zero => simpa using IsCatacondensedTree.single (combCell 0)
  | succ n ih =>
    rw [Finset.range_add_one, Finset.image_insert]
    apply IsCatacondensedTree.attach ih
    · rintro hb
      obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp hb
      have := combCell_injective ei
      have := Finset.mem_range.mp hi
      omega
    · obtain ⟨p,⟨hp,adj⟩,unique⟩ := older_neighbor n
      refine ⟨combCell p, ⟨Finset.mem_image.mpr ⟨p,Finset.mem_range.mpr hp,rfl⟩,adj⟩, ?_⟩
      rintro x ⟨hx,ha⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact congrArg combCell (unique i ⟨Finset.mem_range.mp hi,ha⟩)

theorem combSystem_catacondensed (k : ℕ) : IsCatacondensedTree (combSystem k) :=
  prefix_tree (18*k+3)

theorem combSystem_benzenoid (k : ℕ) : IsBenzenoid (combSystem k) :=
  (combSystem_catacondensed k).isBenzenoid

/-- The two alternating triples of directions, expressed in axial coordinates. -/
private def triple (parity : ℕ) (a b : Cell) : Prop :=
  if parity = 0 then
    (b.1 = a.1+1 ∧ b.2 = a.2) ∨ (b.1 = a.1-1 ∧ b.2 = a.2+1) ∨
    (b.1 = a.1 ∧ b.2 = a.2-1)
  else
    (b.1 = a.1 ∧ b.2 = a.2+1) ∨ (b.1 = a.1-1 ∧ b.2 = a.2) ∨
    (b.1 = a.1+1 ∧ b.2 = a.2-1)

private theorem arm_triple (m n : ℕ) (ha : Adj (armCell m) (armCell n)) :
    triple ((m+1)%2) (armCell m) (armCell n) := by
  have h := (adj_iff_bounds.mp ha).2
  rcases armCases m with ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ | ⟨_,hm⟩ <;>
    rcases armCases n with ⟨_,hn⟩ | ⟨_,hn⟩ | ⟨_,hn⟩ | ⟨_,hn⟩ | ⟨_,hn⟩ | ⟨_,hn⟩ <;>
    simp only [triple,hm,hn] at h ⊢ <;> split <;>
    have hne := (adj_iff_bounds.mp ha).1 <;> simp only [hm,hn,ne_eq,Prod.mk.injEq] at hne <;> omega

private theorem triple_rot {p : ℕ} {a b : Cell} (h : triple p a b) :
    triple p (rot a) (rot b) := by
  unfold triple at *
  split at h <;> simp_all [rot] <;> omega

private def cellParity : ℕ → Fin 2
  | 0 => 0
  | n+1 => ⟨(n/3+1)%2, Nat.mod_lt _ (by decide)⟩

private theorem comb_triple (i j : ℕ) (ha : Adj (combCell i) (combCell j)) :
    triple (cellParity i).val (combCell i) (combCell j) := by
  cases i with
  | zero =>
    cases j with
    | zero => exact (adj_irrefl _ ha).elim
    | succ n =>
      have hn := (center_adj n).mp ha
      have : n < 3 := by omega
      interval_cases n <;> unfold triple <;> decide
  | succ m =>
    cases j with
    | zero =>
      have hm := (center_adj m).mp (adj_symm ha)
      have : m < 3 := by omega
      interval_cases m <;> unfold triple <;> decide
    | succ n =>
      have hp : m%3 = n%3 ∧ Adj (armCell (m/3)) (armCell (n/3)) := by
        rcases lt_trichotomy m n with h | rfl | h
        · have he := (older_adj h).mp ha
          exact ⟨he.1, (arm_adj (show m/3 < n/3 by omega)).mpr he.2⟩
        · exact (adj_irrefl _ ha).elim
        · have he := (older_adj h).mp (adj_symm ha)
          exact ⟨he.1.symm, adj_symm ((arm_adj (show n/3 < m/3 by omega)).mpr he.2)⟩
      have ht := arm_triple _ _ hp.2
      simp only [combCell,cellParity,rotated,hp.1]
      have hn := Nat.mod_lt n (by decide : 0 < 3)
      interval_cases e : n%3
      · exact ht
      · exact triple_rot ht
      · exact triple_rot (triple_rot ht)

private theorem triple_dir {p : Fin 2} (a : Cell) (i : Fin 6)
    (h : triple p.val a (a + dir i)) : i.val%2 = p.val := by
  fin_cases p <;> fin_cases i <;> simp [triple,dir] at h ⊢ <;> omega

theorem combSystem_alternating (k : ℕ) : AlternatingSides (combSystem k) := by
  classical
  let parity (c : Cell) : Fin 2 := if h : ∃ n, combCell n = c then cellParity h.choose else 0
  refine ⟨parity, ?_⟩
  intro a ha i hb
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨n,_,en⟩ := Finset.mem_image.mp hb
  have hm : ∃ j, combCell j = combCell m := ⟨m,rfl⟩
  have he : hm.choose = m := combCell_injective hm.choose_spec
  simp only [parity,dite_eq_left hm,he]
  exact triple_dir _ i (en ▸ comb_triple m n ⟨i,en⟩)

theorem combSystem_kekulean (k : ℕ) : IsKekulean (combSystem k) :=
  (combSystem_alternating k).isKekulean

/-- Total and root-excluded weights for the arm transfer in the variable t. -/
noncomputable def armStates (t : ℕ[X]) : ℕ → ℕ[X] × ℕ[X]
  | 0 => (1+t, 1)
  | k+1 =>
    let (f,u) := armStates t k
    let excluded := (1+2*t) * ((1+2*t)*f + (t+t*t)*u)
    let selected := t*(1+t)*((1+t)*f+t*u)
    (selected+excluded, excluded)

noncomputable def combTransfer (k : ℕ) : ℕ[X] :=
  let (f,u) := armStates (X+1) k
  f^3 + (X+1)*u^3

private def parent : ℕ → ℕ
  | 0 => 0
  | n+1 => if n/3 = 0 then 0 else 3*armParent (n/3) + n%3 + 1

private theorem parent_lt (n : ℕ) : parent (n+1) < n+1 := by
  simp only [parent]
  split
  · omega
  · unfold armParent; split <;> omega

private theorem adj_parent {i j : ℕ} (h : i < j) :
    Adj (combCell i) (combCell j) ↔ i = parent j := by
  cases j with
  | zero => omega
  | succ n =>
    cases i with
    | zero => rw [combCell,center_adj,parent]; split <;> omega
    | succ m =>
      rw [older_adj (by omega),parent]
      split
      · omega
      · omega

private def independentIndices (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powerset.filter (fun s => ∀ j ∈ s, j ≠ 0 → parent j ∉ s)

private theorem independent_as_faces {s : Finset ℕ} :
    (∀ j ∈ s, j ≠ 0 → parent j ∉ s) ↔ FacesIndependent (s.image combCell) := by
  constructor
  · intro h a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.disjoint_left.mpr
    intro v va vb
    have hab := adj_of_common_vertex ne va vb
    rcases lt_trichotomy i j with ij | rfl | ji
    · exact h j hj (by omega) ((adj_parent ij).mp hab ▸ hi)
    · exact ne rfl
    · exact h i hi (by omega) ((adj_parent ji).mp (adj_symm hab) ▸ hj)
  · intro h j hj hn hp
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have lt := parent_lt n
    have ne : combCell (parent (n+1)) ≠ combCell (n+1) := fun e => (combCell_injective e).not_lt lt
    have dis := h (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hj) ne
    have hc := adj_shared_verts ((adj_parent lt).mpr rfl)
    rw [Finset.disjoint_iff_inter_eq_empty.mp dis,Finset.card_empty] at hc
    omega

private theorem graph_shift_as_indices (k : ℕ) (t : ℕ[X]) :
    (indepPoly (dualGraph (combSystem k))).comp t =
      ∑ s ∈ independentIndices (18*k+4), t^s.card := by
  classical
  rw [indepPoly_dual,sum_comp]
  symm
  apply Finset.sum_bij (fun s _ => s.image combCell)
  · intro s hs
    obtain ⟨sub,h⟩ := Finset.mem_filter.mp hs
    exact mem_independentFaces.mpr ⟨Finset.image_subset_image (Finset.mem_powerset.mp sub),
      independent_as_faces.mp h⟩
  · exact fun _ _ _ _ eq => Finset.image_injective combCell_injective eq
  · intro j hj
    obtain ⟨sub,ind⟩ := mem_independentFaces.mp hj
    let s := (Finset.range (18*k+4)).filter (fun i => combCell i ∈ j)
    have eq : s.image combCell = j := by
      ext a
      constructor
      · rintro ha; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha; exact (Finset.mem_filter.mp hi).2
      · intro ha; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (sub ha)
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,ha⟩,rfl⟩
    exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      independent_as_faces.mpr (by rw [eq]; exact ind)⟩,eq⟩
  · intro s _; rw [X_pow_comp,Finset.card_image_of_injective _ combCell_injective]

private abbrev Weights := ℕ[X] × ℕ[X]

private def pick (a : Weights) (s : Finset ℕ) (i : ℕ) : ℕ[X] :=
  if i ∈ s then a.2 else a.1

private noncomputable def weightSum (n : ℕ) (w : ℕ → Weights) : ℕ[X] :=
  ∑ s ∈ independentIndices n, ∏ i ∈ Finset.range n, pick (w i) s i

private theorem weightSum_const (n : ℕ) (t : ℕ[X]) :
    weightSum n (fun _ => (1,t)) = ∑ s ∈ independentIndices n, t^s.card := by
  classical
  apply Finset.sum_congr rfl
  intro s hs
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  rw [← Finset.prod_const (b := t) (s := s)]
  exact (Finset.prod_subset_one_on_sdiff sub
    (fun i hi => by simp [pick,(Finset.mem_sdiff.mp hi).2])
    (fun i hi => by simp [pick,hi])).symm

private noncomputable def absorb (a b : Weights) : Weights :=
  (a.1*(b.1+b.2), a.2*b.1)

private theorem independent_step (n : ℕ) :
    independentIndices (n+1+1) = independentIndices (n+1) ∪
      ((independentIndices (n+1)).filter (fun s => parent (n+1) ∉ s)).image (insert (n+1)) := by
  classical
  ext s
  simp only [independentIndices,Finset.mem_filter,Finset.mem_powerset,Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨sub,ok⟩
    by_cases h : n+1 ∈ s
    · right
      refine ⟨s.erase (n+1),⟨⟨?_,?_⟩,?_⟩,Finset.insert_erase h⟩
      · intro i hi
        have hl := Finset.mem_range.mp (sub (Finset.mem_of_mem_erase hi))
        exact Finset.mem_range.mpr (by have := Finset.ne_of_mem_erase hi; omega)
      · intro j hj ne hp
        exact ok j (Finset.mem_of_mem_erase hj) ne (Finset.mem_of_mem_erase hp)
      · exact fun hp => ok _ h (by omega) (Finset.mem_of_mem_erase hp)
    · exact Or.inl ⟨fun i hi => Finset.mem_range.mpr (by
        have := Finset.mem_range.mp (sub hi); have : i ≠ n+1 := fun e => h (e ▸ hi); omega),ok⟩
  · rintro (⟨sub,ok⟩ | ⟨a,⟨⟨sub,ok⟩,np⟩,rfl⟩)
    · exact ⟨sub.trans (Finset.range_mono (by omega)),ok⟩
    · refine ⟨?_,?_⟩
      · rw [Finset.range_add_one]
        exact Finset.insert_subset_insert _ sub
      · intro j hj ne hp
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rcases Finset.mem_insert.mp hp with h | h
          · have := parent_lt n; omega
          · exact np h
        · rcases Finset.mem_insert.mp hp with h | h
          · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
            have hl := parent_lt m
            exact (Nat.not_lt_of_ge (Nat.le_of_lt (Finset.mem_range.mp (sub hj)))) (h ▸ hl)
          · exact ok j hj ne h

private theorem weightSum_step (n : ℕ) (w : ℕ → Weights) :
    weightSum (n+2) w =
      weightSum (n+1) (Function.update w (parent (n+1)) (absorb (w (parent (n+1))) (w (n+1)))) := by
  classical
  let j := n+1
  let p := parent j
  let W (s : Finset ℕ) := ∏ i ∈ Finset.range j, pick (w i) s i
  have old {s} (h : s ∈ independentIndices j) : s ⊆ Finset.range j :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have fresh {s} (h : s ∈ independentIndices j) : j ∉ s :=
    fun hj => (Nat.lt_irrefl j) (Finset.mem_range.mp (old h hj))
  have dis : Disjoint (independentIndices j)
      (((independentIndices j).filter (fun s => p ∉ s)).image (insert j)) := by
    apply Finset.disjoint_left.mpr
    intro s hs hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact fresh hs (Finset.mem_insert_self ..)
  have inj : Set.InjOn (fun s : Finset ℕ => insert j s) (((independentIndices j).filter (fun s => p ∉ s)) : Set (Finset ℕ)) := by
    intro a ha b hb eq
    have he := congrArg (fun s : Finset ℕ => s.erase j) eq
    simpa [Finset.erase_insert (fresh (Finset.mem_filter.mp ha).1),
      Finset.erase_insert (fresh (Finset.mem_filter.mp hb).1)] using he
  have extold (s : Finset ℕ) (hs : s ∈ independentIndices j) :
      (∏ i ∈ Finset.range (j+1), pick (w i) s i) = W s * (w j).1 := by
    rw [Finset.prod_range_succ]; simp only [pick,ite_eq_right (fresh hs)]; rfl
  have extnew (s : Finset ℕ) :
      (∏ i ∈ Finset.range (j+1), pick (w i) (insert j s) i) = W s * (w j).2 := by
    rw [Finset.prod_range_succ]
    simp only [pick,Finset.mem_insert_self,ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [pick,ne_of_lt (Finset.mem_range.mp hi)]
  unfold weightSum
  rw [independent_step,Finset.sum_union dis,Finset.sum_image inj,Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [extold s hs]
  have hp : p ∈ Finset.range j := Finset.mem_range.mpr (parent_lt n)
  let u := Function.update w p (absorb (w p) (w j))
  have prod_eq : (∏ i ∈ Finset.range j, pick (u i) s i) =
      (∏ i ∈ (Finset.range j).erase p, pick (w i) s i) * pick (u p) s p := by
    rw [← Finset.prod_erase_mul _ _ hp]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [show u i = w i from Function.update_of_ne (Finset.ne_of_mem_erase hi) ..]
  rw [prod_eq]
  change W s * (w j).1 + (if p ∉ s then
    ∏ i ∈ Finset.range (j+1), pick (w i) (insert j s) i else 0) = _
  rw [extnew]
  by_cases sp : p ∈ s <;> simp only [sp,not_true_eq_false,not_false_eq_true,ite_false,ite_true,add_zero] <;>
    dsimp only [W] <;> rw [← Finset.prod_erase_mul _ _ hp] <;>
    simp [pick,sp,u,absorb] <;> ring

private theorem weightSum_congr {n : ℕ} {w v : ℕ → Weights}
    (h : ∀ i < n, w i = v i) : weightSum n w = weightSum n v := by
  apply Finset.sum_congr rfl
  intro s _
  exact Finset.prod_congr rfl (fun i hi => congrArg (fun a => pick a s i) (h i (Finset.mem_range.mp hi)))

private def layerWeight (r : Weights) (w : ℕ → Weights) : ℕ → Weights
  | 0 => r
  | i+1 => w (i/3)

private noncomputable def layers (n : ℕ) (r : Weights) (w : ℕ → Weights) :=
  weightSum (3*n+1) (layerWeight r w)

private theorem layers_step (n : ℕ) (hn : 0 < n) (r : Weights) (w : ℕ → Weights) :
    layers (n+1) r w = layers n r
      (Function.update w (armParent n) (absorb (w (armParent n)) (w n))) := by
  let q := armParent n
  have hq : q < n := by dsimp [q,armParent]; split <;> omega
  have hp (a : ℕ) (ha : a < 3) : parent (3*n+a+1) = 3*q+a+1 := by
    rw [parent,show (3*n+a)/3 = n by omega,ite_eq_right (by omega),show (3*n+a)%3 = a by omega]
  have p0 : parent (3*n+1) = 3*q+1 := hp 0 (by decide)
  have p1 : parent (3*n+2) = 3*q+2 := hp 1 (by decide)
  have p2 : parent (3*n+3) = 3*q+3 := hp 2 (by decide)
  unfold layers
  rw [show 3*(n+1)+1 = 3*n+4 by omega,weightSum_step (3*n+2),weightSum_step (3*n+1),
    weightSum_step (3*n),p0,p1,p2]
  apply weightSum_congr
  intro i _
  have val (a b : ℕ) (hb : b < 3) : layerWeight r w (3*a+b+1) = w a := by
    simp only [layerWeight,show (3*a+b)/3 = a by omega]
  cases i with
  | zero => simp [Function.update_apply,layerWeight]
  | succ i =>
    simp only [Function.update_apply]
    simp (disch := omega) only [ite_eq_right,val q 0 (by decide),val q 1 (by decide),
      val q 2 (by decide),val n 0 (by decide),val n 1 (by decide),val n 2 (by decide)]
    simp only [layerWeight,Function.update_apply]
    split_ifs <;> first | rfl | (exfalso; omega)

private theorem weightSum_one (w : ℕ → Weights) : weightSum 1 w = (w 0).1 + (w 0).2 := by
  have h : independentIndices 1 = {∅,{0}} := by decide
  simp [weightSum,h,pick]

private theorem layers_one (r : Weights) (w : ℕ → Weights) :
    layers 1 r w = r.1*((w 0).1+(w 0).2)^3 + r.2*((w 0).1)^3 := by
  unfold layers
  change weightSum 4 _ = _
  rw [weightSum_step 2,weightSum_step 1,weightSum_step 0,weightSum_one]
  simp [parent,layerWeight,absorb]
  ring

private noncomputable def tipWeights (t : ℕ[X]) (n : ℕ) (a : Weights) : ℕ → Weights :=
  Function.update (fun _ => (1,t)) n a

private noncomputable def nextTip (t : ℕ[X]) (b : Weights) : Weights :=
  let f := b.1+b.2
  ((1+2*t)*((1+2*t)*f+(t+t*t)*b.1), t*(1+t)*((1+t)*f+t*b.1))

private theorem layers_comb_step (k : ℕ) (t : ℕ[X]) (r b : Weights) :
    layers (6*(k+1)+1) r (tipWeights t (6*(k+1)) b) =
      layers (6*k+1) r (tipWeights t (6*k) (nextTip t b)) := by
  let m := 6*k
  change layers (m+7) r (tipWeights t (m+6) b) = layers (m+1) r (tipWeights t m (nextTip t b))
  rw [layers_step (m+6) (by omega),layers_step (m+5) (by omega),layers_step (m+4) (by omega),
    layers_step (m+3) (by omega),layers_step (m+2) (by omega),layers_step (m+1) (by omega)]
  have p1 : armParent (m+1) = m := by dsimp [m,armParent]; split <;> omega
  have p2 : armParent (m+2) = m+1 := by dsimp [m,armParent]; split <;> omega
  have p3 : armParent (m+3) = m := by dsimp [m,armParent]; split <;> omega
  have p4 : armParent (m+4) = m+3 := by dsimp [m,armParent]; split <;> omega
  have p5 : armParent (m+5) = m+4 := by dsimp [m,armParent]; split <;> omega
  have p6 : armParent (m+6) = m+5 := by dsimp [m,armParent]; split <;> omega
  rw [p1,p2,p3,p4,p5,p6]
  apply weightSum_congr
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    change i+1 < 3*(m+1)+1 at hi
    simp only [layerWeight]
    by_cases eq : i/3 = m
    · rw [eq]
      simp [tipWeights,nextTip,absorb]
      constructor <;> ring
    · have before : i/3 < m := by omega
      have diff (a : ℕ) : i/3 ≠ m+a := by omega
      simp [tipWeights,Function.update_of_ne,eq,diff]

private noncomputable def tipState (t : ℕ[X]) : ℕ → Weights
  | 0 => (1,t)
  | k+1 => nextTip t (tipState t k)

private theorem tipState_arm (t : ℕ[X]) (k : ℕ) :
    armStates t k = ((tipState t k).1+(tipState t k).2,(tipState t k).1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [tipState,armStates,ih,nextTip]; exact Prod.ext (add_comm ..) rfl

private theorem layers_peel (k j : ℕ) (t : ℕ[X]) (r : Weights) :
    layers (6*k+1) r (tipWeights t (6*k) (tipState t j)) =
      layers 1 r (tipWeights t 0 (tipState t (j+k))) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [layers_comb_step]
    exact (show j+1+k = j+(k+1) by omega) ▸ ih (j+1)

theorem zzPoly_comb (k : ℕ) : zzPoly (combSystem k) = combTransfer k := by
  let t : ℕ[X] := X+1
  rw [zzPoly_eq_indepPoly_shift (combSystem_catacondensed k) (combSystem_alternating k),
    graph_shift_as_indices,← weightSum_const]
  have eq : weightSum (18*k+4) (fun _ => (1,t)) =
      layers (6*k+1) (1,t) (tipWeights t (6*k) (tipState t 0)) := by
    unfold layers
    rw [show 3*(6*k+1)+1 = 18*k+4 by omega]
    apply weightSum_congr
    intro i _
    cases i <;> simp [layerWeight,tipWeights,tipState,Function.update_apply]
  rw [eq,layers_peel,layers_one]
  unfold combTransfer
  rw [tipState_arm]
  simp [tipWeights,t]

/-- The first two coefficients in descending order, padded to a common degree bound. -/
private structure TopTwo (f : ℕ[X]) (d a b : ℕ) : Prop where
  bound : f.natDegree ≤ d
  lead : (f.reflect d).coeff 0 = a
  next : (f.reflect d).coeff 1 = b

private theorem TopTwo.add {f g : ℕ[X]} {d a b c e : ℕ}
    (h : TopTwo f d a b) (h' : TopTwo g d c e) : TopTwo (f+g) d (a+c) (b+e) :=
  ⟨natDegree_add_le_of_degree_le h.bound h'.bound,
   by rw [reflect_add,coeff_add,h.lead,h'.lead], by rw [reflect_add,coeff_add,h.next,h'.next]⟩

private theorem TopTwo.mul {f g : ℕ[X]} {d r a b c e : ℕ}
    (h : TopTwo f d a b) (h' : TopTwo g r c e) : TopTwo (f*g) (d+r) (a*c) (a*e+b*c) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.bound h'.bound),
   by rw [reflect_mul _ _ h.bound h'.bound, mul_coeff_zero, h.lead, h'.lead],
   by rw [reflect_mul _ _ h.bound h'.bound, mul_coeff_one, h.lead, h'.lead,h.next,h'.next]⟩

private theorem TopTwo.pad {f : ℕ[X]} {d a b : ℕ} (h : TopTwo f d a b) :
    TopTwo f (d+1) 0 a := by
  have ho : TopTwo 1 1 0 1 := ⟨by simp, by simp, by simp⟩
  simpa using h.mul ho

private theorem TopTwo.cube {f : ℕ[X]} {d a b : ℕ} (h : TopTwo f d a b) :
    TopTwo (f^3) (3*d) (a^3) (3*a^2*b) := by
  convert (h.mul h).mul h using 1 <;> ring

private noncomputable def firstWeight : ℕ[X] := C 1 * X^3 + C 9 * X^2 + C 20 * X + C 13
private noncomputable def secondWeight : ℕ[X] := C 3 * X^3 + C 13 * X^2 + C 18 * X + C 8
private noncomputable def excludedFirst : ℕ[X] := C 4 * X^2 + C 12 * X + C 9
private noncomputable def excludedSecond : ℕ[X] := C 2 * X^3 + C 9 * X^2 + C 13 * X + C 6

private theorem arm_step (k : ℕ) :
    let (f,u) := armStates (X+1) k
    armStates (X+1) (k+1) =
      (f*firstWeight + u*secondWeight, f*excludedFirst + u*excludedSecond) := by
  generalize he : armStates (X+1) k = z
  cases z with
  | mk f u =>
    simp only [armStates,he]
    unfold firstWeight secondWeight excludedFirst excludedSecond
    norm_num
    constructor <;> ring

private theorem weight_bounds : TopTwo firstWeight 3 1 9 ∧ TopTwo secondWeight 3 3 13 ∧
    TopTwo excludedFirst 2 4 12 ∧ TopTwo excludedSecond 3 2 9 := by
  unfold firstWeight secondWeight excludedFirst excludedSecond
  refine ⟨⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩, ⟨?_,?_,?_⟩⟩ <;>
    first | (solve | compute_degree) | norm_num [coeff_reflect,revAt_le,coeff_add,coeff_C_mul,
      coeff_X_pow,coeff_X,coeff_C,coeff_one]

private theorem arm_top (k : ℕ) : ∃ s u w : ℕ,
    TopTwo (armStates (X+1) k).1 (3*k+1) 1 s ∧
    TopTwo (armStates (X+1) k).2 (3*k) u w ∧
    s + 3*k + 13 = 15*2^k ∧ u + 4 = 5*2^k := by
  induction k with
  | zero =>
    refine ⟨2,1,0,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,rfl,rfl⟩ <;>
      simp [armStates,coeff_one]
  | succ k ih =>
    obtain ⟨s,u,w,hf,hu,hs,hn⟩ := ih
    obtain ⟨ha,hb,hc,hd⟩ := weight_bounds
    have h1 := hf.mul ha
    have h2 := (hu.mul hb).pad
    have h3 := hf.mul hc
    have h4 := hu.mul hd
    have hF := h1.add (show TopTwo _ (3*k+1+3) 0 (u*3) from h2)
    have hU := h3.add (show TopTwo _ (3*k+1+2) _ _ from h4)
    have step := arm_step k
    rw [step]
    refine ⟨9+s+3*u,4+2*u,12+4*s+9*u+2*w,?_,?_,?_,?_⟩
    · convert hF using 1
      ring
    · convert hU using 1 <;> ring
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega

theorem combTransfer_tail (k : ℕ) :
    (combTransfer k).natDegree = 9*k+3 ∧
    (combTransfer k).coeff (9*k+3) = 1 ∧
    (combTransfer k).coeff (9*k+2) + 9*k+39 = 45*2^k ∧
    (5*2^k-4)^3 ≤ (combTransfer k).coeff (9*k+1) := by
  obtain ⟨s,u,w,hf,hu,hs,hn⟩ := arm_top k
  have ht : TopTwo (X+1) 1 1 1 := ⟨by compute_degree,by simp,by simp [coeff_one]⟩
  have hF := hf.cube
  have hU := ht.mul hu.cube
  let f := (armStates (X+1) k).1
  let g := (X+1)*(armStates (X+1) k).2^3
  have hF' : TopTwo (f^3) (9*k+3) 1 (3*s) := by
    dsimp [f]
    convert hF using 1
    ring
  have hU' : TopTwo g (9*k+1) (u^3) (3*u^2*w+u^3) := by
    dsimp [g]; convert hU using 1 <;> ring
  have hz : combTransfer k = f^3+g := rfl
  have hZ : TopTwo (combTransfer k) (9*k+3) (1+0) (3*s+0) := by
    rw [hz]; exact hF'.add hU'.pad.pad
  have hl : (combTransfer k).coeff (9*k+3) = 1 := by
    simpa only [coeff_reflect,revAt_zero] using hZ.lead
  have hd := le_natDegree_of_ne_zero (show (combTransfer k).coeff (9*k+3) ≠ 0 by omega)
  have hnext := hZ.next
  rw [coeff_reflect,revAt_le (by omega : 1 ≤ 9*k+3)] at hnext
  rw [show 9*k+3-1 = 9*k+2 by omega] at hnext
  have hlow := hU'.lead
  rw [coeff_reflect,revAt_zero] at hlow
  refine ⟨Nat.le_antisymm hZ.bound hd,hl,by omega,?_⟩
  rw [hz,coeff_add,hlow,show 5*2^k-4 = u by omega]
  omega

theorem combTransfer_unbounded (M : ℕ) : ∃ k : ℕ,
    M * ((combTransfer k).coeff (9*k+2))^2 <
      (combTransfer k).coeff (9*k+1) * (combTransfer k).coeff (9*k+3) := by
  let k := 2025*M+1
  refine ⟨k,?_⟩
  obtain ⟨_,hl,hn,hb⟩ := combTransfer_tail k
  rw [hl,mul_one]
  have he : 2025*M < 2^k := lt_trans (by dsimp [k]; omega) (Nat.lt_two_pow_self (n := k))
  have hpos : 0 < 2^k := by positivity
  calc
    _ ≤ M * (45*2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2025*M * (2^k)^2 := by ring
    _ < (2^k)*(2^k)^2 := Nat.mul_lt_mul_of_pos_right he (by positivity)
    _ = (2^k)^3 := by ring
    _ ≤ (5*2^k-4)^3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := hb

private theorem armStates_comp (k : ℕ) (t : ℕ[X]) :
    armStates t k = ((armStates X k).1.comp t,(armStates X k).2.comp t) := by
  induction k with
  | zero => simp [armStates,add_comp]
  | succ k ih =>
    rw [armStates,ih,armStates]
    simp [add_comp,mul_comp]

theorem zzPoly_comb_recurrence (k : ℕ) :
    zzPoly (combSystem k) = ((armStates X k).1.comp (X+1))^3 +
      (X+1)*((armStates X k).2.comp (X+1))^3 := by
  rw [zzPoly_comb,combTransfer,armStates_comp k (X+1)]

theorem zzPoly_comb_tail (k : ℕ) :
    let d := 9*k+3
    let p := zzPoly (combSystem k)
    p.natDegree = d ∧ p.coeff d = 1 ∧
      p.coeff (d-1) = 45*2^k-9*k-39 ∧ (5*2^k-4)^3 ≤ p.coeff (d-2) := by
  dsimp only
  rw [zzPoly_comb]
  obtain ⟨hd,hl,hn,hb⟩ := combTransfer_tail k
  exact ⟨hd,hl,by rw [show 9*k+3-1 = 9*k+2 by omega]; omega,hb⟩

theorem combSystem_right_half_antitone (k : ℕ) (m : ℕ) (hm : 9*k+3 ≤ 2*m+1) :
    (zzPoly (combSystem k)).coeff (m+1) ≤ (zzPoly (combSystem k)).coeff m := by
  have shift := zzPoly_eq_indepPoly_shift (combSystem_catacondensed k) (combSystem_alternating k)
  have degree := (zzPoly_comb_tail k).1
  rw [shift, natDegree_comp, ← C_1 (R := ℕ), natDegree_X_add_C, mul_one] at degree
  rw [shift]
  exact right_half_antitone _ m (degree.trans_le hm)

/-- The ratio at the penultimate coefficient is at least 2^k / 2025. -/
theorem zzPoly_comb_exponential_bound (k : ℕ) :
    let p := zzPoly (combSystem k)
    2^k * (p.coeff (9*k+2))^2 ≤ 2025 * (p.coeff (9*k+1) * p.coeff (9*k+3)) := by
  dsimp only
  rw [zzPoly_comb]
  obtain ⟨_,hl,hn,hb⟩ := combTransfer_tail k
  rw [hl,mul_one]
  have pos : 0 < 2^k := by positivity
  calc
    _ ≤ 2^k * (45*2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2025*(2^k)^3 := by ring
    _ ≤ 2025*(5*2^k-4)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := Nat.mul_le_mul_left _ hb

theorem zz_log_concavity_unbounded_failure :
    ∀ M : ℕ, ∃ H : Finset Cell, IsBenzenoid H ∧ IsKekulean H ∧
      ∃ m : ℕ, 0 < m ∧ (zzPoly H).coeff (m-1) * (zzPoly H).coeff (m+1) >
        M * ((zzPoly H).coeff m)^2 := by
  intro M
  obtain ⟨k,hk⟩ := combTransfer_unbounded M
  exact ⟨combSystem k,combSystem_benzenoid k,combSystem_kekulean k,9*k+2,by omega,
    by simpa only [zzPoly_comb,show 9*k+2-1 = 9*k+1 by omega] using hk⟩

theorem zz_log_concavity_false :
    ∃ H : Finset Cell, IsBenzenoid H ∧ IsKekulean H ∧
      ∃ m : ℕ, 0 < m ∧ (zzPoly H).coeff (m-1) * (zzPoly H).coeff (m+1) >
        ((zzPoly H).coeff m)^2 := by
  simpa only [one_mul] using zz_log_concavity_unbounded_failure 1

end ZZUnimodality
