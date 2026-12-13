import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import ChemPaperLib.Kinetics.MassAction

noncomputable section

open scoped BigOperators
open Finset

namespace Papers.DeficiencyTheory.DirectedLaplacian

open ChemPaperLib.Kinetics

variable {V : Type*} [Fintype V]

/-- Column convention: a weight from `i` to `j` transfers mass from `i` to `j`. -/
def L (w : V → V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  LinearMap.pi fun j =>
    ∑ i, ((w i j) • (LinearMap.proj i : (V → ℝ) →ₗ[ℝ] ℝ) -
      (w j i) • (LinearMap.proj j : (V → ℝ) →ₗ[ℝ] ℝ))

theorem L_apply (w : V → V → ℝ) (z : V → ℝ) (j : V) :
    L w z j = ∑ i, (w i j * z i - w j i * z j) := by
  simp [L, LinearMap.sum_apply, smul_eq_mul]

theorem mass_zero (w : V → V → ℝ) (z : V → ℝ) :
    (∑ j, L w z j) = 0 := by
  simp only [L_apply, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr Finset.sum_comm

private theorem split_L (w : V → V → ℝ) (z : V → ℝ) (j : V) :
    L w z j = (∑ i, w i j * z i) - (∑ i, w j i) * z j := by
  rw [L_apply, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem balance {w : V → V → ℝ} {z : V → ℝ}
    (hz : z ∈ LinearMap.ker (L w)) (j : V) :
    (∑ i, w i j * z i) = (∑ i, w j i) * z j := by
  have h := congrFun (show L w z = 0 from hz) j
  rw [split_L] at h
  exact sub_eq_zero.mp h

/-- The real kernel is closed under pointwise absolute value. -/
theorem abs_mem_ker {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {z : V → ℝ} (hz : z ∈ LinearMap.ker (L w)) :
    (fun i => |z i|) ∈ LinearMap.ker (L w) := by
  let u : V → ℝ := fun i => |z i|
  have hab (i j : V) : |w i j| = w i j := abs_of_nonneg (hw i j)
  have hle (j : V) : 0 ≤ L w u j := by
    rw [split_L]
    apply sub_nonneg.mpr
    have h := Finset.abs_sum_le_sum_abs (fun i => w i j * z i) Finset.univ
    rw [balance hz j, abs_mul,
      abs_of_nonneg (Finset.sum_nonneg (fun i _ => hw j i))] at h
    simpa only [abs_mul, hab, u] using h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (fun j _ => hle j)).mp (mass_zero w u)
  exact funext (fun j => hall j (Finset.mem_univ j))

/-- Nonzero support, including for signed kernel vectors. -/
def supp (z : V → ℝ) : Finset V :=
  Finset.univ.filter (fun i => z i ≠ 0)

@[simp] theorem mem_supp {z : V → ℝ} {i : V} :
    i ∈ supp z ↔ z i ≠ 0 := by simp [supp]

def Forward (w : V → V → ℝ) (A : Finset V) : Prop :=
  ∀ ⦃i j⦄, i ∈ A → 0 < w i j → j ∈ A

def Good (w : V → V → ℝ) (A : Finset V) : Prop :=
  A.Nonempty ∧ Forward w A

abbrev Reach (w : V → V → ℝ) (i j : V) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < w a b) i j

/-- Minimal nonempty forward-closed sets, characterized by mutual reachability in `terminal_iff`. -/
abbrev Terminal (w : V → V → ℝ) :=
  {A : Finset V // Minimal (Good w) A}

noncomputable instance terminalFintype (w : V → V → ℝ) :
    Fintype (Terminal w) := Fintype.ofFinite _

omit [Fintype V] in
private theorem forward_path {w : V → V → ℝ} {A : Finset V}
    (hf : Forward w A) {i j : V} (hi : i ∈ A) (hp : Reach w i j) :
    j ∈ A := by
  induction hp with
  | refl => exact hi
  | tail _ he ih => exact hf ih he

theorem terminal_iff (w : V → V → ℝ) (A : Finset V) :
    Minimal (Good w) A ↔ Good w A ∧
      ∀ i ∈ A, ∀ j ∈ A, Reach w i j := by
  classical
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i hi j hj
    let D := Finset.univ.filter (fun k => Reach w i k)
    have hd (k : V) : k ∈ D ↔ Reach w i k := by simp [D]
    have hg : Good w D := by
      refine ⟨⟨i, (hd i).2 .refl⟩, ?_⟩
      intro k l hk he
      exact (hd l).2 (((hd k).1 hk).tail he)
    have hDA : D ≤ A := fun k hk => forward_path h.1.2 hi ((hd k).1 hk)
    have heq : A = D := h.eq_of_ge hg hDA
    exact (hd j).1 (heq ▸ hj)
  · rintro ⟨hg, hreach⟩
    refine ⟨hg, ?_⟩
    intro D hD hDA
    obtain ⟨i, hi⟩ := hD.1
    intro j hj
    exact forward_path hD.2 hi (hreach i (hDA hi) j hj)

private theorem supp_good {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {z : V → ℝ} (hz : z ∈ LinearMap.ker (L w)) (hn : z ≠ 0) :
    Good w (supp z) := by
  classical
  constructor
  · by_contra h
    apply hn
    funext i
    by_contra hi
    exact h ⟨i, mem_supp.mpr hi⟩
  · intro i j hi he
    apply mem_supp.mpr
    intro hj
    have hb := balance (abs_mem_ker hw hz) j
    simp only [hj, abs_zero, mul_zero] at hb
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (fun k _ => mul_nonneg (hw k j) (abs_nonneg (z k)))).mp hb
    exact (mul_pos he (abs_pos.mpr (mem_supp.mp hi))).ne'
      (hterm i (Finset.mem_univ i))

/-- Coordinate subspace for a fixed set of vertices. -/
private def supported (A : Finset V) : Submodule ℝ (V → ℝ) where
  carrier := {z | ∀ j, j ∉ A → z j = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy j hj := by simp [hx j hj, hy j hj]
  smul_mem' r x hx j hj := by simp [hx j hj]

private theorem invariant {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {A : Finset V} (hf : Forward w A) :
    ∀ z ∈ supported A, L w z ∈ supported A := by
  intro z hz j hj
  rw [L_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hzj := hz j hj
  by_cases hi : i ∈ A
  · have hwij : w i j = 0 :=
      le_antisymm (le_of_not_gt (fun hp => hj (hf hi hp))) (hw i j)
    simp [hwij, hzj]
  · simp [hz i hi, hzj]

private theorem supported_nonzero {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {A : Finset V} (hg : Good w A) :
    ∃ z : V → ℝ, z ∈ supported A ∧ z ∈ LinearMap.ker (L w) ∧ z ≠ 0 := by
  classical
  let U := supported A
  let T : U →ₗ[ℝ] U := (L w).restrict (invariant hw hg.2)
  obtain ⟨k, hk⟩ := hg.1
  let d : U := ⟨fun j => if j = k then 1 else 0, by
    intro j hj
    have h : j ≠ k := fun e => hj (e ▸ hk)
    simp [h]⟩
  have hns : ¬Function.Surjective T := by
    intro hs
    obtain ⟨x, hx⟩ := hs d
    have h := congrArg (fun y : U => ∑ j, (y : V → ℝ) j) hx
    change (∑ j, L w (x : V → ℝ) j) =
      ∑ j : V, (if j = k then (1 : ℝ) else 0) at h
    simp [mass_zero] at h
  have hex : ∃ z : U, T z = 0 ∧ z ≠ 0 := by
    by_contra! h
    exact hns (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)))
  obtain ⟨z, hz, hn⟩ := hex
  exact ⟨z, z.property, congrArg Subtype.val hz, fun h => hn (Subtype.ext h)⟩

/-- One kernel vector with exact support and strict positivity on the class. -/
theorem terminal_vector {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (C : Terminal w) :
    ∃ z : LinearMap.ker (L w),
      (∀ j ∈ C.val, 0 < (z : V → ℝ) j) ∧
      (∀ j ∉ C.val, (z : V → ℝ) j = 0) := by
  obtain ⟨x, hA, hx, hn⟩ := supported_nonzero hw C.property.1
  have hs := supp_good hw hx hn
  have hsub : supp x ≤ C.val := by
    intro j hj
    by_contra h
    exact (mem_supp.mp hj) (hA j h)
  have heq : C.val = supp x := C.property.eq_of_ge hs hsub
  refine ⟨⟨fun j => |x j|, abs_mem_ker hw hx⟩, ?_, ?_⟩
  · intro j hj
    exact abs_pos.mpr (mem_supp.mp (heq ▸ hj))
  · intro j hj
    change |x j| = 0
    rw [hA j hj, abs_zero]

private def rep {w : V → V → ℝ} (C : Terminal w) : V :=
  Classical.choose C.property.1.1

omit [Fintype V] in
private theorem rep_mem {w : V → V → ℝ} (C : Terminal w) :
    rep C ∈ C.val := Classical.choose_spec C.property.1.1

omit [Fintype V] in
private theorem eq_of_common {w : V → V → ℝ} (C D : Terminal w)
    {i : V} (hc : i ∈ C.val) (hd : i ∈ D.val) : C = D := by
  classical
  let A := C.val ∩ D.val
  have hg : Good w A := by
    refine ⟨⟨i, Finset.mem_inter.mpr ⟨hc, hd⟩⟩, ?_⟩
    intro j k hj he
    obtain ⟨hjC, hjD⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_inter.mpr
      ⟨C.property.1.2 hjC he, D.property.1.2 hjD he⟩
  have hC : C.val = A := C.property.eq_of_ge hg Finset.inter_subset_left
  have hD : D.val = A := D.property.eq_of_ge hg Finset.inter_subset_right
  exact Subtype.ext (hC.trans hD.symm)

private theorem detected {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {z : V → ℝ} (hz : z ∈ LinearMap.ker (L w))
    (h : ∀ C : Terminal w, z (rep C) = 0) : z = 0 := by
  by_contra hn
  obtain ⟨A, hA, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (Good w) (supp z) (supp_good hw hz hn)
  let C : Terminal w := ⟨A, hmin⟩
  exact (mem_supp.mp (hA (rep_mem C))) (h C)

/-- A basis indexed by the terminal SCCs, positive exactly on its own SCC. -/
theorem exists_terminal_basis {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    ∃ b : Module.Basis (Terminal w) ℝ (LinearMap.ker (L w)),
      ∀ C, (∀ j ∈ C.val, 0 < (b C : V → ℝ) j) ∧
        (∀ j ∉ C.val, (b C : V → ℝ) j = 0) := by
  classical
  let K := LinearMap.ker (L w)
  let E : K →ₗ[ℝ] (Terminal w → ℝ) :=
    LinearMap.pi fun C => (LinearMap.proj (rep C)).comp K.subtype
  have ev (z : K) (C : Terminal w) : E z C = (z : V → ℝ) (rep C) := rfl
  have hinj : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    apply Subtype.ext
    exact detected hw z.property (fun C => congrFun hz C)
  choose q hp hzero using terminal_vector hw
  let u (C : Terminal w) : K := ((q C : V → ℝ) (rep C))⁻¹ • q C
  have up (C : Terminal w) (j : V) (hj : j ∈ C.val) :
      0 < (u C : V → ℝ) j :=
    mul_pos (inv_pos.mpr (hp C _ (rep_mem C))) (hp C j hj)
  have uz (C : Terminal w) (j : V) (hj : j ∉ C.val) :
      (u C : V → ℝ) j = 0 := by
    change ((q C : V → ℝ) (rep C))⁻¹ * (q C : V → ℝ) j = 0
    rw [hzero C j hj, mul_zero]
  have hsingle (C : Terminal w) : E (u C) = Pi.single C 1 := by
    funext D
    rw [ev]
    by_cases e : C = D
    · subst D
      change ((q C : V → ℝ) (rep C))⁻¹ * (q C : V → ℝ) (rep C) = _
      simp [(hp C _ (rep_mem C)).ne']
    · have hout : rep D ∉ C.val :=
        fun hj => e (eq_of_common C D hj (rep_mem D))
      simp [uz C _ hout, Ne.symm e]
  have hsur : Function.Surjective E := by
    intro y
    refine ⟨∑ C, y C • u C, ?_⟩
    rw [map_sum]
    simp only [map_smul, hsingle]
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      (Pi.basisFun ℝ (Terminal w)).sum_repr y
  let e := LinearEquiv.ofBijective E ⟨hinj, hsur⟩
  let b := Module.Basis.ofEquivFun e
  have hb (C : Terminal w) : b C = u C := by
    change (Module.Basis.ofEquivFun e) C = u C
    rw [Module.Basis.coe_ofEquivFun]
    apply e.injective
    exact (e.apply_symm_apply _).trans (hsingle C).symm
  exact ⟨b, fun C => by rw [hb]; exact ⟨up C, uz C⟩⟩

theorem finrank_ker {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    Module.finrank ℝ (LinearMap.ker (L w)) = Fintype.card (Terminal w) := by
  obtain ⟨b, _⟩ := exists_terminal_basis hw
  exact Module.finrank_eq_card_basis b

theorem strongly_connected [Nonempty V] {w : V → V → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hconn : ∀ i j, Reach w i j) :
    ∃ p : V → ℝ, (∀ i, 0 < p i) ∧
      LinearMap.ker (L w) = Submodule.span ℝ ({p} : Set (V → ℝ)) ∧
      Module.finrank ℝ (LinearMap.ker (L w)) = 1 := by
  classical
  have hg : Good w Finset.univ :=
    ⟨Finset.univ_nonempty, fun {_ _} _ _ => Finset.mem_univ _⟩
  let C : Terminal w := ⟨Finset.univ,
    (terminal_iff w Finset.univ).mpr ⟨hg, fun i _ j _ => hconn i j⟩⟩
  obtain ⟨q, hq, _⟩ := terminal_vector hw C
  let p : V → ℝ := q
  have hp (i : V) : 0 < p i := hq i (Finset.mem_univ i)
  let k : V := Classical.choice ‹Nonempty V›
  have hkdet (z : V → ℝ) (hz : z ∈ LinearMap.ker (L w)) (hk : z k = 0) :
      z = 0 := by
    by_contra hn
    obtain ⟨hne, hf⟩ := supp_good hw hz hn
    obtain ⟨i, hi⟩ := hne
    exact (mem_supp.mp (forward_path hf hi (hconn i k))) hk
  have hspan : LinearMap.ker (L w) = Submodule.span ℝ ({p} : Set (V → ℝ)) := by
    apply le_antisymm
    · intro z hz
      let r := z k / p k
      have hd : z - r • p ∈ LinearMap.ker (L w) :=
        (LinearMap.ker (L w)).sub_mem hz ((LinearMap.ker (L w)).smul_mem r q.property)
      have hdk : (z - r • p) k = 0 := by
        change z k - (z k / p k) * p k = 0
        rw [div_mul_cancel₀ _ (hp k).ne', sub_self]
      exact Submodule.mem_span_singleton.mpr
        ⟨r, (sub_eq_zero.mp (hkdet _ hd hdk)).symm⟩
    · apply Submodule.span_le.mpr
      intro x hx
      obtain rfl : x = p := Set.mem_singleton_iff.mp hx
      exact q.property
  have hn : p ≠ 0 := fun h => (hp k).ne' (congrFun h k)
  exact ⟨p, hp, hspan, by rw [hspan, finrank_span_singleton hn]⟩

section ReactionNetwork

open ChemPaperLib.Kinetics.ReactionNetwork

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- Sum of the rates of all channels from `i` to `j`, including parallel channels. -/
def networkWeight (k : Rates R) (i j : C) : ℝ :=
  ∑ r, if N.source r = i ∧ N.target r = j then k r else 0

theorem networkWeight_nonneg {k : Rates R} (hk : PosRates k) (i j : C) :
    0 ≤ networkWeight N k i j :=
  Finset.sum_nonneg fun r _ => ite_nonneg (hk r).le le_rfl

theorem networkWeight_pos_iff {k : Rates R} (hk : PosRates k) (i j : C) :
    0 < networkWeight N k i j ↔ N.HasEdge i j := by
  unfold networkWeight HasEdge
  rw [Finset.sum_pos_iff_of_nonneg (fun r _ => ite_nonneg (hk r).le le_rfl)]
  simp only [Finset.mem_univ, true_and]
  exact exists_congr fun r => by split_ifs <;> simp_all [hk r]

theorem network_laplacian_eq (k : Rates R) : N.laplacian k = L (networkWeight N k) := by
  apply LinearMap.ext
  intro z
  funext j
  change (∑ r, (k r * z (N.source r)) • N.incidenceColumn r) j = _
  rw [L_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, incidenceColumn, Pi.sub_apply, mul_sub,
    networkWeight, Finset.sum_mul, Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro r _
  · simp [ite_and, ite_mul, Pi.single_apply, eq_comm]
  · by_cases h : j = N.source r <;> simp [ite_mul, eq_comm, h]

private theorem network_reach_iff {k : Rates R} (hk : PosRates k) (i j : C) :
    Reach (networkWeight N k) i j ↔ N.Reaches i j := by
  constructor
  · exact Relation.ReflTransGen.mono (fun a b => (networkWeight_pos_iff N hk a b).mp) i j
  · exact Relation.ReflTransGen.mono (fun a b => (networkWeight_pos_iff N hk a b).mpr) i j

abbrev TerminalSCC := {K : N.StrongLinkageClass // N.IsTerminalStrongLinkageClass K}

private def classVertices (K : N.StrongLinkageClass) : Finset C := by
  classical
  exact univ.filter fun i => N.strongClassOf i = K

@[simp] private theorem mem_classVertices (K : N.StrongLinkageClass) (i : C) :
    i ∈ classVertices N K ↔ N.strongClassOf i = K := by classical simp [classVertices]

private def terminalSet {k : Rates R} (hk : PosRates k) (K : TerminalSCC N) :
    Terminal (networkWeight N k) := by
  refine ⟨classVertices N K, (terminal_iff _ _).mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
  · obtain ⟨i, hi⟩ := Quotient.exists_rep K.val
    exact ⟨i, (mem_classVertices N _ i).mpr hi⟩
  · intro i j hi he
    obtain ⟨r, rfl, rfl⟩ := (networkWeight_pos_iff N hk i j).mp he
    exact (mem_classVertices N _ _).mpr (K.property r ((mem_classVertices N _ _).mp hi))
  · intro i hi j hj
    have h := ((mem_classVertices N _ _).mp hi).trans ((mem_classVertices N _ _).mp hj).symm
    exact (network_reach_iff N hk i j).mpr ((Quotient.exact h : N.Reaches i j ∧ _).1)

private theorem terminalSet_bijective {k : Rates R} (hk : PosRates k) :
    Function.Bijective (terminalSet N hk) := by
  constructor
  · intro K J h
    obtain ⟨i, hi⟩ := (terminalSet N hk K).property.1.1
    have hj := h ▸ hi
    exact Subtype.ext (((mem_classVertices N _ _).mp hi).symm.trans ((mem_classVertices N _ _).mp hj))
  · intro A
    let i := rep A
    have hi := rep_mem A
    have ha := ((terminal_iff _ _).mp A.property).2
    have hmem (j : C) : j ∈ A.val ↔ N.strongClassOf j = N.strongClassOf i := by
      constructor
      · intro hj
        exact Quotient.sound (show N.Reaches j i ∧ N.Reaches i j from
          ⟨(network_reach_iff N hk _ _).mp (ha j hj i hi),
           (network_reach_iff N hk _ _).mp (ha i hi j hj)⟩)
      · intro h
        have hh : N.Reaches j i ∧ N.Reaches i j := Quotient.exact h
        exact forward_path A.property.1.2 hi ((network_reach_iff N hk _ _).mpr hh.2)
    have ht : N.IsTerminalStrongLinkageClass (N.strongClassOf i) := by
      intro r hr
      exact (hmem _).mp (A.property.1.2 ((hmem _).mpr hr)
        ((networkWeight_pos_iff N hk _ _).mpr ⟨r, rfl, rfl⟩))
    refine ⟨⟨_, ht⟩, Subtype.ext (Finset.ext fun j => ?_)⟩
    exact (mem_classVertices N _ j).trans (hmem j).symm

/-- The native network kernel basis indexed by the network's quotient SCCs. -/
theorem network_terminal_basis {k : Rates R} (hk : PosRates k) :
    ∃ b : Module.Basis (TerminalSCC N) ℝ (LinearMap.ker (N.laplacian k)),
      ∀ K, (∀ j, N.strongClassOf j = K.val → 0 < (b K : C → ℝ) j) ∧
        (∀ j, N.strongClassOf j ≠ K.val → (b K : C → ℝ) j = 0) := by
  classical
  rw [network_laplacian_eq]
  obtain ⟨b, hb⟩ := exists_terminal_basis (networkWeight_nonneg N hk)
  let e := Equiv.ofBijective (terminalSet N hk) (terminalSet_bijective N hk)
  refine ⟨b.reindex e.symm, fun K => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact ⟨fun j hj => (hb (e K)).1 j ((mem_classVertices N _ _).mpr hj),
    fun j hj => (hb (e K)).2 j (fun h => hj ((mem_classVertices N _ _).mp h))⟩

theorem network_finrank_ker {k : Rates R} (hk : PosRates k) :
    Module.finrank ℝ (LinearMap.ker (N.laplacian k)) = Nat.card (TerminalSCC N) := by
  classical
  let _ := Fintype.ofFinite (TerminalSCC N)
  obtain ⟨b, _⟩ := network_terminal_basis N hk
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis b

private theorem linkage_eq_of_reaches {a b : C} (h : N.Reaches a b) :
    N.linkageClassOf a = N.linkageClassOf b := by
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (Quotient.sound (.rel _ _ he))

private def terminalLink (K : TerminalSCC N) : N.LinkageClass := N.linkageClassOf K.val.out

private theorem linkage_of_terminal (K : TerminalSCC N) (a : C) (h : N.strongClassOf a = K.val) :
    N.linkageClassOf a = terminalLink N K := by
  have he : N.strongClassOf a = N.strongClassOf K.val.out := h.trans (Quotient.out_eq _).symm
  exact linkage_eq_of_reaches N ((Quotient.exact he : N.Reaches _ _ ∧ _).1)

private theorem terminalLink_bijective
    (h : ∀ Q : N.LinkageClass, ∃! K : N.StrongLinkageClass,
      N.IsTerminalStrongLinkageClass K ∧ ∃ a, N.linkageClassOf a = Q ∧ N.strongClassOf a = K) :
    Function.Bijective (terminalLink N) := by
  constructor
  · intro K J he
    obtain ⟨M, _, hu⟩ := h (terminalLink N J)
    apply Subtype.ext
    exact (hu K.val ⟨K.property, K.val.out, he, Quotient.out_eq _⟩).trans
      (hu J.val ⟨J.property, J.val.out, rfl, Quotient.out_eq _⟩).symm
  · intro Q
    obtain ⟨K, ⟨ht, a, ha, he⟩, _⟩ := h Q
    exact ⟨⟨K, ht⟩, (linkage_of_terminal N ⟨K, ht⟩ a he).symm.trans ha⟩

/-- Aggregate vertex masses over a partition constant along reactions. Its kernel bounds the
incidence range. Equality of dimensions then identifies both reaction-network ranges. -/
private theorem range_eq_of_partition {Q : Type*} [Fintype Q] (f : C → Q)
    (hs : Function.Surjective f) (he : ∀ r, f (N.source r) = f (N.target r))
    {k : Rates R} (hk : PosRates k) (hc : Nat.card (TerminalSCC N) = Fintype.card Q) :
    LinearMap.range (N.laplacian k) = LinearMap.range N.incidenceMap := by
  classical
  let H : (C → ℝ) →ₗ[ℝ] (Q → ℝ) := columnMap (fun i : C => Pi.single (f i) (1 : ℝ))
  have Hsingle (i : C) : H (Pi.single i 1) = Pi.single (f i) 1 := columnMap_single _ _
  have Honto : Function.Surjective H := by
    choose g hg using hs
    intro y
    refine ⟨∑ q, y q • Pi.single (g q) 1, ?_⟩
    simp only [map_sum, map_smul, Hsingle, hg]
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ Q).sum_repr y
  have hincl : LinearMap.range N.incidenceMap ≤ LinearMap.ker H := by
    rintro _ ⟨v, rfl⟩
    change H (∑ r, v r • N.incidenceColumn r) = 0
    simp [map_sum, incidenceColumn, Hsingle, he]
  apply Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _)
  have h₁ := (N.laplacian k).finrank_range_add_finrank_ker
  have h₂ := H.finrank_range_add_finrank_ker
  rw [network_finrank_ker N hk, hc] at h₁
  rw [LinearMap.range_eq_top.mpr Honto, finrank_top, Module.finrank_pi] at h₂
  have h₃ := Submodule.finrank_mono hincl
  change Module.finrank ℝ (LinearMap.range N.incidenceMap) ≤
    Module.finrank ℝ (LinearMap.range (N.laplacian k))
  omega

/-- One terminal SCC in each linkage class suffices, also when there are transient vertices. -/
theorem range_eq_of_one_terminal_per_linkage {k : Rates R} (hk : PosRates k)
    (h : ∀ Q : N.LinkageClass, ∃! K : N.StrongLinkageClass,
      N.IsTerminalStrongLinkageClass K ∧ ∃ a, N.linkageClassOf a = Q ∧ N.strongClassOf a = K) :
    LinearMap.range (N.laplacian k) = LinearMap.range N.incidenceMap := by
  classical
  let _ := Fintype.ofFinite N.LinkageClass
  apply range_eq_of_partition N N.linkageClassOf (fun Q => Quotient.exists_rep Q)
    (fun r => Quotient.sound (.rel _ _ ⟨r, rfl, rfl⟩)) hk
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective _ (terminalLink_bijective N h))

/-- Single-terminal form, with uniqueness stated on the repository's strong classes. -/
theorem range_eq_of_single_terminal {k : Rates R} (hk : PosRates k)
    (h : ∃! K : N.StrongLinkageClass, N.IsTerminalStrongLinkageClass K) :
    LinearMap.range (N.laplacian k) = LinearMap.range N.incidenceMap := by
  obtain ⟨K, hK, hu⟩ := h
  apply range_eq_of_partition N (fun _ => ()) (fun _ => ⟨K.out, rfl⟩) (fun _ => rfl) hk
  rw [Fintype.card_unit, Nat.card_eq_one_iff_exists]
  exact ⟨⟨K, hK⟩, fun J => Subtype.ext (hu J.val J.property)⟩

private theorem strong_eq_of_weak (hw : N.IsWeaklyReversible) {a b : C}
    (h : N.linkageClassOf a = N.linkageClassOf b) : N.strongClassOf a = N.strongClassOf b := by
  have hh : Relation.EqvGen N.HasEdge a b := Quotient.exact h
  clear h
  induction hh with
  | rel i j h =>
    obtain ⟨r, rfl, rfl⟩ := h
    exact Quotient.sound (show N.Reaches _ _ ∧ N.Reaches _ _ from
      ⟨.single ⟨r, rfl, rfl⟩, hw r⟩)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

private theorem weak_one_terminal (hw : N.IsWeaklyReversible) (Q : N.LinkageClass) :
    ∃! K : N.StrongLinkageClass, N.IsTerminalStrongLinkageClass K ∧
      ∃ a, N.linkageClassOf a = Q ∧ N.strongClassOf a = K := by
  refine ⟨N.strongClassOf Q.out, ⟨?_, Q.out, Quotient.out_eq _, rfl⟩, ?_⟩
  · intro r hr
    have he : N.linkageClassOf (N.source r) = N.linkageClassOf (N.target r) :=
      Quotient.sound (.rel _ _ ⟨r, rfl, rfl⟩)
    exact (strong_eq_of_weak N hw he).symm.trans hr
  · rintro K ⟨_, a, ha, rfl⟩
    exact strong_eq_of_weak N hw (ha.trans (Quotient.out_eq _).symm)

/-- In a weakly reversible network each linkage class supplies exactly one basis vector,
positive throughout that class and zero on all other classes. -/
theorem weakly_reversible_basis {k : Rates R} (hk : PosRates k) (hw : N.IsWeaklyReversible) :
    ∃ b : Module.Basis N.LinkageClass ℝ (LinearMap.ker (N.laplacian k)),
      ∀ Q, (∀ j, N.linkageClassOf j = Q → 0 < (b Q : C → ℝ) j) ∧
        (∀ j, N.linkageClassOf j ≠ Q → (b Q : C → ℝ) j = 0) := by
  obtain ⟨b, hb⟩ := network_terminal_basis N hk
  let e := Equiv.ofBijective _ (terminalLink_bijective N (weak_one_terminal N hw))
  refine ⟨b.reindex e, fun Q => ?_⟩
  rw [Module.Basis.reindex_apply]
  let K := e.symm Q
  have hQ : terminalLink N K = Q := e.apply_symm_apply Q
  constructor
  · intro j hj
    apply (hb K).1
    exact (strong_eq_of_weak N hw (hj.trans hQ.symm)).trans (Quotient.out_eq _)
  · intro j hj
    exact (hb K).2 j (fun he => hj ((linkage_of_terminal N K j he).trans hQ))

/-- Fixing the value at a vertex removes the positive scalar freedom on its linkage class. -/
theorem weakly_reversible_unique_normalized {k : Rates R} (hk : PosRates k)
    (hw : N.IsWeaklyReversible) (i : C) :
    ∃! z : LinearMap.ker (N.laplacian k), (z : C → ℝ) i = 1 ∧
      (∀ j, N.linkageClassOf j = N.linkageClassOf i → 0 < (z : C → ℝ) j) ∧
      (∀ j, N.linkageClassOf j ≠ N.linkageClassOf i → (z : C → ℝ) j = 0) := by
  obtain ⟨b, hb⟩ := weakly_reversible_basis N hk hw
  let q := b (N.linkageClassOf i)
  obtain ⟨hp, hz⟩ := hb (N.linkageClassOf i)
  have hqi : 0 < (q : C → ℝ) i := hp i rfl
  let z := ((q : C → ℝ) i)⁻¹ • q
  have hzi : (z : C → ℝ) i = 1 := inv_mul_cancel₀ hqi.ne'
  have hzero (j : C) (hj : N.linkageClassOf j ≠ N.linkageClassOf i) : (z : C → ℝ) j = 0 :=
    mul_eq_zero_of_right _ (hz j hj)
  refine ⟨z, ⟨hzi, fun j hj => mul_pos (inv_pos.mpr hqi) (hp j hj), hzero⟩, ?_⟩
  rintro y ⟨hyi, _, hyzero⟩
  let d : C → ℝ := (y : C → ℝ) - (z : C → ℝ)
  have hd : d ∈ LinearMap.ker (L (networkWeight N k)) := by
    rw [← network_laplacian_eq]
    exact (LinearMap.ker _).sub_mem y.property z.property
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨⟨j, hj⟩, hf⟩ := supp_good (networkWeight_nonneg N hk) hd hn
  have hclass : N.linkageClassOf j = N.linkageClassOf i := by
    by_contra h
    apply mem_supp.mp hj
    change (y : C → ℝ) j - (z : C → ℝ) j = 0
    rw [hyzero j h, hzero j h, sub_self]
  have hr : N.Reaches j i ∧ N.Reaches i j := Quotient.exact (strong_eq_of_weak N hw hclass)
  have hi := forward_path hf hj ((network_reach_iff N hk j i).mpr hr.1)
  apply mem_supp.mp hi
  change (y : C → ℝ) i - (z : C → ℝ) i = 0
  rw [hyi, hzi, sub_self]

end ReactionNetwork

end Papers.DeficiencyTheory.DirectedLaplacian

end
