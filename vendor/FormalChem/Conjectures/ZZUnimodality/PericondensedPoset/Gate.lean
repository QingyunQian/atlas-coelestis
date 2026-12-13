import Conjectures.ZZUnimodality.PericondensedPoset.Filters

open Finset Polynomial
namespace ZZPericondensedPoset
noncomputable section
variable {P : Type*} [PartialOrder P] [Fintype P] {C A : Finset P}

structure GatedChain (C A : Finset P) : Prop where
  nonempty : C.Nonempty
  chain : IsChain (· ≤ ·) (C : Set P)
  anti : IsAntichain (· ≤ ·) (A : Set P)
  below : ∀ c ∈ C, ∀ a ∈ A, c < a

private structure Rows (C A : Finset P) where
  base : C
  point : (C × A) ↪ P
  bounds : ∀ c a, base.val < point (c,a) ∧ point (c,a) ≤ a.val
  discrete : ∀ c a b, point (c,a) ≤ point (c,b) → a = b

private theorem rows_exist (H : HasN3PrincipalFilters P) (g : GatedChain C A) :
    Nonempty (Rows C A) := by
  classical
  obtain ⟨c,hc⟩ := g.nonempty
  obtain ⟨p, _, hp⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ C) c hc
  obtain ⟨q, _, hq⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ C) c hc
  have pmin (x : C) : p ≤ x.val := (g.chain.total hp.prop x.property).elim id (hp.2 x.property)
  have qmax (x : C) : x.val ≤ q := (g.chain.total x.property hq.prop).elim id (hq.2 x.property)
  obtain ⟨e⟩ := H p
  let u (x : C) : Set.Ici p := ⟨x.val,pmin x⟩
  let v (a : A) : Set.Ici p := ⟨a.val,(pmin ⟨q,hq.prop⟩).trans (g.below q hq.prop _ a.property).le⟩
  let top : C := ⟨q,hq.prop⟩
  let T (x : C) (a : A) : Grid := fun i => e.coord (u x) i + (e.coord (v a) i - e.coord (u top) i)
  have htop (x : C) : e.coord (u x) ≤ e.coord (u top) := e.coord.monotone (qmax x)
  have hbot (a : A) : e.coord (u top) ≤ e.coord (v a) := e.coord.monotone (g.below q hq.prop _ a.property).le
  have hle (x : C) (a : A) : T x a ≤ e.coord (v a) := by
    intro i
    exact (Nat.add_le_add_right (htop x i) _).trans_eq (Nat.add_sub_of_le (hbot a i))
  let t (x : C) (a : A) := e.lift (T x a) (e.lower (hle x a) (Set.mem_range_self _))
  have coord (x : C) (a : A) : e.coord (t x a) = T x a := e.coord_lift _ _
  have reflect (x y : C) (a b : A) (hyx : y.val ≤ x.val) (h : T x a ≤ T y b) : a = b := by
    apply Subtype.ext
    apply g.anti.eq a.property b.property
    change v a ≤ v b
    apply e.coord.le_iff_le.mp
    intro i
    have cancel (x y a b q : ℕ) (hyx : y ≤ x) (ha : q ≤ a) (hb : q ≤ b)
        (hab : x + (a-q) ≤ y + (b-q)) : a ≤ b := by omega
    have h'' := e.coord.monotone (show u y ≤ u x from hyx) i
    exact cancel _ _ _ _ _ h'' (hbot a i) (hbot b i) (h i)
  let point (z : C × A) : P := (t z.1 z.2).val
  have inj : Function.Injective point := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have he : T x a = T y b := (coord x a).symm.trans
      ((congrArg e.coord (Subtype.ext h : t x a = t y b)).trans (coord y b))
    have hab := (g.chain.total x.property y.property).elim
      (fun hxy => (reflect y x b a hxy he.ge).symm) (fun hyx => reflect x y a b hyx he.le)
    subst b
    have he' : e.coord (u x) = e.coord (u y) := by
      funext i; exact Nat.add_right_cancel (congrFun he i)
    have hxy : x = y := Subtype.ext (congrArg (fun z : Set.Ici p => z.val) (e.coord.injective he'))
    cases hxy; rfl
  refine ⟨⟨⟨p,hp.prop⟩, ⟨point,inj⟩, ?_, ?_⟩⟩
  · intro x a
    have hne : p ≠ (t x a).val := by
      intro h
      have hz := (coord x a).symm.trans ((congrArg e.coord
        (Subtype.ext h.symm : t x a = ⟨p,le_rfl⟩)).trans e.coord_base)
      have heq : v a ≤ u top := e.coord.le_iff_le.mp (by
        intro i; have hi := congrFun hz i
        change e.coord (u x) i + (e.coord (v a) i - e.coord (u top) i) = 0 at hi
        change e.coord (v a) i ≤ e.coord (u top) i
        omega)
      exact (g.below q hq.prop _ a.property).not_ge heq
    exact ⟨lt_of_le_of_ne (t x a).property hne,
      (show t x a ≤ v a from e.coord.le_iff_le.mp ((coord x a).trans_le (hle x a)))⟩
  · intro x a b hab
    exact reflect x x a b le_rfl (by
      rw [← coord, ← coord]; exact e.coord.monotone (show t x a ≤ t x b from hab))

omit [Fintype P] in
private theorem card_bound_inside (r : Rows C A) (S : Finset P) (hb : r.base.val ∈ S)
    (hs : ∀ z, r.point z ∈ S) : C.card * A.card + 1 ≤ S.card := by
  classical
  let f : Option (↥C × ↥A) → ↥S
    | none => ⟨r.base.val,hb⟩
    | some z => ⟨r.point z,hs z⟩
  have inj : Function.Injective f := by
    intro x y he
    have h := congrArg (fun s : S => s.val) he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some z => exact ((r.bounds z.1 z.2).1.ne h).elim
    | some z =>
      cases y with
      | none => exact ((r.bounds z.1 z.2).1.ne' h).elim
      | some w => exact congrArg some (r.point.injective h)
  simpa using Fintype.card_le_of_injective f inj

theorem gated_chain_antichain_card_bound (H : HasN3PrincipalFilters P) (g : GatedChain C A) :
    C.card * A.card + 1 ≤ Fintype.card P := by
  classical
  obtain ⟨r⟩ := rows_exist H g
  simpa using card_bound_inside r univ (mem_univ _) (fun _ => mem_univ _)

theorem gated_chain_antichain_coeff_bound (H : HasN3PrincipalFilters P) (g : GatedChain C A)
    {k : ℕ} (hk : 1 ≤ k) :
    C.card * A.card.choose k ≤ (antichainPoly P).coeff k := by
  classical
  obtain ⟨r⟩ := rows_exist H g
  let subsets := (univ : Finset (↥A)).powersetCard k
  let row (c : C) : ↥A ↪ P := ⟨fun a => r.point (c,a), fun _ _ he => (Prod.mk.inj (r.point.injective he)).2⟩
  let f (z : ↥C × ↥subsets) : {a : Antichain P // a.val.card = k} :=
    ⟨⟨z.2.val.map (row z.1), by
      intro a ha b hb hne hab
      obtain ⟨a', _, rfl⟩ := mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := mem_map.mp hb
      exact hne (congrArg (row z.1) (r.discrete _ _ _ hab))⟩, by
      rw [card_map]; exact (mem_powersetCard.mp z.2.property).2⟩
  have inj : Function.Injective f := by
    rintro ⟨c,s⟩ ⟨d,t⟩ h
    have he := congrArg (fun z : {a : Antichain P // a.val.card = k} => z.val.val) h
    change s.val.map (row c) = t.val.map (row d) at he
    have hn : s.val.Nonempty := card_pos.mp ((mem_powersetCard.mp s.property).2.symm ▸ hk)
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,_,hb⟩ := mem_map.mp (he ▸ (mem_map.mpr ⟨a,ha,rfl⟩ : row c a ∈ s.val.map (row c)))
    have hdc : d = c := (Prod.mk.inj (r.point.injective hb)).1
    subst d
    exact Prod.ext rfl (Subtype.ext (map_injective _ he))
  rw [antichainPoly_coeff]
  simpa only [Fintype.card_prod, Fintype.card_coe, subsets, card_powersetCard, card_univ] using Fintype.card_le_of_injective f inj

/-- The chain and antichain parts partition the specified induced ordinal sum. -/
theorem no_order_convex_ordinal_sum (H : HasN3PrincipalFilters P) (g : GatedChain C A)
    (hC : 2 ≤ C.card) (hA : 2 ≤ A.card) : ¬ Set.OrdConnected ((C : Set P) ∪ A) := by
  classical
  intro h
  obtain ⟨r⟩ := rows_exist H g
  have hc := card_bound_inside r (C ∪ A) (mem_union_left _ r.base.property) (by
    intro z
    exact (SetLike.mem_coe.mp (show r.point z ∈ ((C ∪ A : Finset P) : Set P) from by
      rw [coe_union]; exact h.out (Or.inl r.base.property) (Or.inr z.2.property)
        ⟨(r.bounds z.1 z.2).1.le,(r.bounds z.1 z.2).2⟩)))
  have hu := card_union_le C A
  have := Nat.mul_le_mul (show 1 ≤ C.card - 1 by omega) (show 1 ≤ A.card - 1 by omega)
  have hc' : C.card = (C.card - 1) + 1 := by omega
  have ha' : A.card = (A.card - 1) + 1 := by omega
  nlinarith [hc'.trans (by rfl), ha']

end
end ZZPericondensedPoset
