import Conjectures.ZZUnimodality.HexagonalSystems.HexSystem
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sum

namespace ZZBlockGraph

/-- A vertex separator is tested on walks in the graph after deleting x. -/
def Avoids {V : Type*} (G : SimpleGraph V) (x u v : V) : Prop :=
  ∃ p : G.Walk u v, x ∉ p.support

def Inseparable {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∀ x, x ≠ u → x ≠ v → Avoids G x u v

/-- A block is a maximal set of pairwise inseparable vertices, including bridges
and the singleton in a one-vertex connected graph. -/
def IsBlock {V : Type*} (G : SimpleGraph V) (B : Finset V) : Prop :=
  Maximal (fun s : Finset V => ∀ u ∈ s, ∀ v ∈ s, Inseparable G u v) B

def IsCutVertex {V : Type*} (G : SimpleGraph V) (x : V) : Prop :=
  ∃ u v, u ≠ x ∧ v ≠ x ∧ G.Reachable u v ∧ ¬ Avoids G x u v

open scoped Classical in
structure IsBlockGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop where
  connected : G.Connected
  blocks_clique : ∀ B, IsBlock G B → G.IsClique B
  intersection : ∀ B D, IsBlock G B → IsBlock G D → B ≠ D → (B ∩ D).card ≤ 1
  cut : ∀ B D, IsBlock G B → IsBlock G D → B ≠ D → ∀ x ∈ B ∩ D, IsCutVertex G x
  membership : ∀ x, ((Finset.univ : Finset (Finset V)).filter fun B => IsBlock G B ∧ x ∈ B).card ≤ 3

/-- The bipartite graph between physical vertices and their block labels. -/
def incidence {V C : Type*} (bags : V → Finset C) : SimpleGraph (V ⊕ C) where
  Adj
    | .inl v, .inr c | .inr c, .inl v => c ∈ bags v
    | _,_ => False
  symm := ⟨by rintro (_|_) (_|_) h <;> exact h⟩
  loopless := ⟨by rintro (_|_) <;> exact id⟩

theorem incidence_card {V C : Type*} [Fintype V] [Fintype C] (bags : V → Finset C) :
    Nat.card (incidence bags).edgeSet = ∑ v, (bags v).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, ← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun (p : Sigma (fun _ : V => C)) _ =>
    s((Sum.inl p.1 : V ⊕ C), Sum.inr p.2))
  · rintro ⟨v,c⟩ h
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_sigma.mp h).2
  · rintro ⟨u,b⟩ _ ⟨v,c⟩ _ eq
    rcases Sym2.eq_iff.mp eq with ⟨hu,hb⟩|⟨bad,_⟩
    · cases Sum.inl.inj hu; cases Sum.inr.inj hb; rfl
    · contradiction
  · rintro e he
    obtain ⟨(_|c),(_|d)⟩ := e
    all_goals have h := SimpleGraph.mem_edgeFinset.mp he
    · exact False.elim h
    · exact ⟨⟨_,d⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · exact ⟨⟨_,c⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h⟩,Sym2.eq_swap⟩
    · exact False.elim h

private theorem unavoidable {V : Type*} {G : SimpleGraph V} (tree : G.IsTree)
    {u v x : V} {p : G.Walk u v} (hp : p.IsPath) (hx : x ∈ p.support) : ¬ Avoids G x u v := by
  classical
  rintro ⟨q,hq⟩
  have eq := tree.isAcyclic.subsingleton_path u v |>.elim (⟨p,hp⟩ : G.Path u v) q.toPath
  exact hq (q.support_toPath_subset_support ((congrArg Subtype.val eq) ▸ hx))

private theorem toBag {V C : Type*} {bags : V → Finset C} {v c} (h : c ∈ bags v) :
    (incidence bags).Adj (.inl v) (.inr c) := h

private theorem lift_avoiding {V C : Type*} {G : SimpleGraph V} {bags : V → Finset C}
    (cover : ∀ {u v}, G.Adj u v → ∃ d, d ∈ bags u ∧ d ∈ bags v) {x u v}
    (p : G.Walk u v) (hx : x ∉ p.support) : Avoids (incidence bags) (.inl x) (.inl u) (.inl v) := by
  induction p with
  | nil => exact ⟨.nil,by simpa using hx⟩
  | @cons u w v edge p ih =>
    obtain ⟨d,du,dw⟩ := cover edge
    have h : x ≠ u ∧ x ∉ p.support := by simpa using hx
    obtain ⟨q,hq⟩ := ih h.2
    exact ⟨.cons (toBag du) (.cons (toBag dw).symm q),by simpa using And.intro h.1 hq⟩

private theorem lift_reachable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (edges : ∀ {u v}, G.Adj u v → H.Reachable (f u) (f v))
    {u v} (r : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons edge _ ih => exact (edges edge).trans ih

private theorem inseparable_adj {V : Type*} {G : SimpleGraph V} {u v : V} (adj : G.Adj u v) :
    Inseparable G u v := fun _ xu xv => ⟨.cons adj .nil,by simp [xu,xv]⟩

private theorem inseparable_self {V : Type*} (G : SimpleGraph V) (u : V) : Inseparable G u u :=
  fun _ h _ => ⟨.nil,by simp [h]⟩

/-- A simple path from one physical vertex to another begins by passing through a
block and then a different physical vertex. If the endpoints share no block,
that second physical vertex separates them. -/
private theorem path_separates {V C : Type*} {bags : V → Finset C} (tree : (incidence bags).IsTree)
    {u v : V} (ne : u ≠ v) (apart : ¬∃ d, d ∈ bags u ∧ d ∈ bags v) :
    ∃ x, x ≠ u ∧ x ≠ v ∧ ¬ Avoids (incidence bags) (.inl x) (.inl u) (.inl v) := by
  obtain ⟨p,hp⟩ := tree.connected.exists_isPath (.inl u) (.inl v)
  generalize hu : (Sum.inl u : V ⊕ C) = start at p hp
  cases p with
  | nil => exact (ne (Sum.inl.inj hu)).elim
  | @cons _ a _ h q =>
    subst start
    cases a with
    | inl a => exact False.elim h
    | inr d =>
      generalize he : (Sum.inl v : V ⊕ C) = stop at q
      cases q with
      | nil => contradiction
      | @cons _ y _ dy rest =>
        subst stop
        cases y with
        | inr _ => exact False.elim dy
        | inl x =>
          have path : ((rest.cons dy).cons h).IsPath := hp
          have xu : x ≠ u := by
            intro eq; subst x
            exact (SimpleGraph.Walk.cons_isPath_iff _ _).mp path |>.2
              (List.mem_cons_of_mem _ rest.start_mem_support)
          have xv : x ≠ v := fun eq => apart ⟨d,h,eq ▸ dy⟩
          exact ⟨x,xu,xv,unavoidable tree path (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest.start_mem_support))⟩

private theorem two_blocks_separate {V C : Type*} {bags : V → Finset C}
    (tree : (incidence bags).IsTree) {c d : C} (cd : c ≠ d) {x u v : V}
    (xc : c ∈ bags x) (xd : d ∈ bags x) (uc : c ∈ bags u) (vd : d ∈ bags v)
    (ux : u ≠ x) (vx : v ≠ x) (uv : u ≠ v) :
    ¬ Avoids (incidence bags) (.inl x) (.inl u) (.inl v) := by
  let p : (incidence bags).Walk (.inl u) (.inl v) :=
    .cons (toBag uc) (.cons (toBag xc).symm (.cons (toBag xd) (.cons (toBag vd).symm .nil)))
  have path : p.IsPath := by simp [p,ux,vx.symm,uv,cd]
  exact unavoidable tree path (by simp [p])

private theorem unique_bag {V C : Type*} {bags : V → Finset C} (tree : (incidence bags).IsTree)
    {u v : V} (uv : u ≠ v) {c d : C} (uc : c ∈ bags u) (vc : c ∈ bags v)
    (ud : d ∈ bags u) (vd : d ∈ bags v) : c = d := by
  let p : (incidence bags).Walk (.inl u) (.inl v) := .cons (toBag uc) (.cons (toBag vc).symm .nil)
  let q : (incidence bags).Walk (.inl u) (.inl v) := .cons (toBag ud) (.cons (toBag vd).symm .nil)
  have eq := tree.isAcyclic.subsingleton_path (.inl u) (.inl v) |>.elim
    ⟨p,by simp [p,uv]⟩ ⟨q,by simp [q,uv]⟩
  apply Sum.inr.inj
  simpa only [p,q,SimpleGraph.Walk.snd_cons] using congrArg (fun w : (incidence bags).Path (.inl u) (.inl v) => w.val.snd) eq

/-- An incidence tree presents the maximal blocks of its intersection graph.
A singleton label can be redundant. Every maximal block is still an entire
label class, so the incidence bound also bounds the number of maximal blocks. -/
theorem isBlockGraph_of_incidence {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (G : SimpleGraph V) (bags : V → Finset C) (tree : (incidence bags).IsTree)
    (inh : ∀ v, (bags v).Nonempty) (used : ∀ c, ∃ v, c ∈ bags v)
    (adj : ∀ u v, G.Adj u v ↔ u ≠ v ∧ ∃ c, c ∈ bags u ∧ c ∈ bags v)
    (bound : ∀ v, (bags v).card ≤ 3) : IsBlockGraph G := by
  classical
  let label (c : C) := Finset.univ.filter (fun v => c ∈ bags v)
  have mem {c v} : v ∈ label c ↔ c ∈ bags v := by simp [label]
  have project : ∀ u v : V, G.Reachable u v := by
    let f : V ⊕ C → V := Sum.elim id (fun c => (used c).choose)
    have inbag (c : C) : c ∈ bags (f (.inr c)) := (used c).choose_spec
    have jump {v : V} {c : C} (h : c ∈ bags v) : G.Reachable v (f (.inr c)) := by
      by_cases eq : v = f (.inr c)
      · rw [eq]
      · exact ((adj ..).mpr ⟨eq,c,h,inbag c⟩).reachable
    intro u v
    apply lift_reachable f _ (tree.connected (.inl u) (.inl v))
    rintro (a|c) (b|d) h
    · exact False.elim h
    · exact jump h
    · exact (jump h).symm
    · exact False.elim h
  have conn : G.Connected := ⟨project⟩
  have cover : ∀ {u v}, G.Adj u v → ∃ d, d ∈ bags u ∧ d ∈ bags v := fun h => ((adj ..).mp h).2
  have clique {K} (block : IsBlock G K) : G.IsClique K := by
    intro u hu v hv ne
    by_contra no
    have separate := path_separates tree ne (fun e => no ((adj ..).mpr ⟨ne,e⟩))
    obtain ⟨x,xu,xv,sep⟩ := separate
    obtain ⟨p,nx⟩ := block.1 u hu v hv x xu xv
    exact sep (lift_avoiding cover p nx)
  have insep (c : C) : ∀ u ∈ label c, ∀ v ∈ label c, Inseparable G u v := by
    intro u hu v hv
    by_cases eq : u = v
    · subst v; exact inseparable_self G u
    · exact inseparable_adj ((adj ..).mpr ⟨eq,c,mem.mp hu,mem.mp hv⟩)
  have labels {K} (block : IsBlock G K) : ∃ c, K = label c := by
    obtain ⟨x,hx⟩ : K.Nonempty := by
      by_contra! em
      obtain ⟨z⟩ := ‹Nonempty V›
      obtain ⟨c,hc⟩ := inh z
      have le := block.2 (insep c) (show K ⊆ label c by simp [em])
      simpa [em] using le (mem.mpr hc)
    by_cases single : ∀ v ∈ K, v = x
    · obtain ⟨c,hc⟩ := inh x
      have le : K ⊆ label c := fun v hv => single v hv ▸ mem.mpr hc
      exact ⟨c,Finset.Subset.antisymm le (block.2 (insep c) le)⟩
    · obtain ⟨y,hy,yx⟩ := not_forall₂.mp single
      obtain ⟨c,cx,cy⟩ := cover (clique block hx hy (Ne.symm yx))
      have le : K ⊆ label c := by
        intro z hz
        apply mem.mpr
        by_contra nc
        have zx : z ≠ x := fun eq => nc (eq ▸ cx)
        have zy : z ≠ y := fun eq => nc (eq ▸ cy)
        obtain ⟨d,dx,dz⟩ := cover (clique block hx hz zx.symm)
        have cd : c ≠ d := fun eq => nc (eq ▸ dz)
        obtain ⟨p,nx⟩ := block.1 y hy z hz x (Ne.symm yx) zx.symm
        exact two_blocks_separate tree cd cx dx cy dz yx zx zy.symm (lift_avoiding cover p nx)
      exact ⟨c,Finset.Subset.antisymm le (block.2 (insep c) le)⟩
  refine ⟨conn,fun _ => clique,?_,?_,?_⟩
  · intro K L hK hL ne
    obtain ⟨c,rfl⟩ := labels hK
    obtain ⟨d,rfl⟩ := labels hL
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra uv
    obtain ⟨uc,ud⟩ := Finset.mem_inter.mp hu
    obtain ⟨vc,vd⟩ := Finset.mem_inter.mp hv
    exact ne (congrArg label (unique_bag tree uv (mem.mp uc) (mem.mp vc) (mem.mp ud) (mem.mp vd)))
  · intro K L hK hL ne x hx
    have KL : ¬K ⊆ L := fun sub => ne (Finset.Subset.antisymm sub (hK.2 hL.1 sub))
    have LK : ¬L ⊆ K := fun sub => ne (Finset.Subset.antisymm (hL.2 hK.1 sub) sub)
    obtain ⟨u,uK,uL⟩ := Finset.not_subset.mp KL
    obtain ⟨v,vL,vK⟩ := Finset.not_subset.mp LK
    obtain ⟨xK,xL⟩ := Finset.mem_inter.mp hx
    have ux : u ≠ x := fun e => uL (e ▸ xL)
    have vx : v ≠ x := fun e => vK (e ▸ xK)
    have uv : u ≠ v := fun e => uL (e ▸ vL)
    obtain ⟨c,rfl⟩ := labels hK
    obtain ⟨d,rfl⟩ := labels hL
    refine ⟨u,v,ux,vx,project u v,?_⟩
    rintro ⟨p,hp⟩
    exact two_blocks_separate tree (fun e => ne (congrArg label e)) (mem.mp xK) (mem.mp xL)
      (mem.mp uK) (mem.mp vL) ux vx uv (lift_avoiding cover p hp)
  · intro x
    refine (Finset.card_le_card (t := (bags x).image label) ?_).trans (Finset.card_image_le.trans (bound x))
    intro K h
    obtain ⟨hb,hx⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨c,rfl⟩ := labels hb
    exact Finset.mem_image.mpr ⟨c,mem.mp hx,rfl⟩


theorem incidence_connected {V C : Type*} {G : SimpleGraph V} {bags : V → Finset C}
    (conn : G.Connected) (used : ∀ c, ∃ v, c ∈ bags v)
    (cover : ∀ {u v}, G.Adj u v → ∃ c, c ∈ bags u ∧ c ∈ bags v) : (incidence bags).Connected := by
  obtain ⟨v⟩ := conn.nonempty
  have left (w) : (incidence bags).Reachable (.inl v) (.inl w) := by
    apply lift_reachable Sum.inl _ (conn v w)
    intro u z h
    obtain ⟨c,cu,cz⟩ := cover h
    exact (toBag cu).reachable.trans (toBag cz).symm.reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl v,?_⟩
  rintro (w|c)
  · exact left w
  · obtain ⟨w,hw⟩ := used c
    exact (left w).trans (toBag hw).reachable

end ZZBlockGraph
