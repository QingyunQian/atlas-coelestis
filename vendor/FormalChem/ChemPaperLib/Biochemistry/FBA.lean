import ChemPaperLib.Foundations.Stoichiometry
import ChemPaperLib.Foundations.Farkas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-! # Flux balance analysis and conserved metabolite pools

The primal maximizes a linear objective on steady-state fluxes with finite bounds.
The dual assigns separate nonnegative multipliers to upper and lower bounds.
Along a concentration trajectory, each left-kernel vector gives a conserved pool.
-/

namespace ChemPaperLib.Biochemistry.FBA

open Matrix ChemPaperLib.Foundations
open scoped BigOperators

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def PrimalFeasible (S : Matrix ι κ ℝ) (l u v : κ → ℝ) : Prop :=
  S *ᵥ v = 0 ∧ (∀ j, l j ≤ v j) ∧ (∀ j, v j ≤ u j)

def fluxPolytope (S : Matrix ι κ ℝ) (l u : κ → ℝ) : Set (κ → ℝ) :=
  {v | PrimalFeasible S l u v}

def DualFeasible (S : Matrix ι κ ℝ) (c : κ → ℝ) (y : ι → ℝ) (α β : κ → ℝ) : Prop :=
  Sᵀ *ᵥ y + α - β = c ∧ (∀ j, 0 ≤ α j) ∧ (∀ j, 0 ≤ β j)

def primalObj (c v : κ → ℝ) : ℝ := dotProduct c v

def dualObj (l u α β : κ → ℝ) : ℝ := dotProduct u α - dotProduct l β

variable {S : Matrix ι κ ℝ} {l u v c α β : κ → ℝ} {y : ι → ℝ}

private theorem gap_eq_sum (hp : PrimalFeasible S l u v) (hd : DualFeasible S c y α β) :
    dualObj l u α β - primalObj c v = ∑ j, (α j * (u j - v j) + β j * (v j - l j)) := by
  rw [primalObj, ← hd.1, sub_dotProduct, add_dotProduct, mulVec_transpose, ← dotProduct_mulVec,
    hp.1, dotProduct_zero, zero_add]
  unfold dualObj dotProduct
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem fba_weak_duality (hp : PrimalFeasible S l u v) (hd : DualFeasible S c y α β) :
    primalObj c v ≤ dualObj l u α β := by
  rw [← sub_nonneg, gap_eq_sum hp hd]
  exact Finset.sum_nonneg fun j _ => add_nonneg
    (mul_nonneg (hd.2.1 j) (sub_nonneg.mpr (hp.2.2 j)))
    (mul_nonneg (hd.2.2 j) (sub_nonneg.mpr (hp.2.1 j)))

theorem fba_complementary_slackness_iff (hp : PrimalFeasible S l u v)
    (hd : DualFeasible S c y α β) :
    primalObj c v = dualObj l u α β ↔
      ∀ j, α j * (u j - v j) = 0 ∧ β j * (v j - l j) = 0 := by
  have ha j := mul_nonneg (hd.2.1 j) (sub_nonneg.mpr (hp.2.2 j))
  have hb j := mul_nonneg (hd.2.2 j) (sub_nonneg.mpr (hp.2.1 j))
  rw [eq_comm, ← sub_eq_zero, gap_eq_sum hp hd,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => add_nonneg (ha j) (hb j))]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun j => add_eq_zero_iff_of_nonneg (ha j) (hb j)

omit [Fintype ι] in
theorem isCompact_fluxPolytope (S : Matrix ι κ ℝ) (l u : κ → ℝ) :
    IsCompact (fluxPolytope S l u) := by
  change IsCompact ({v | S *ᵥ v = 0} ∩ Set.Icc l u)
  exact isCompact_Icc.inter_left (isClosed_eq (by unfold mulVec dotProduct; fun_prop)
    continuous_const)

omit [Fintype ι] in
theorem exists_fba_primal_optimal (c : κ → ℝ) (h : (fluxPolytope S l u).Nonempty) :
    ∃ w, PrimalFeasible S l u w ∧ ∀ v, PrimalFeasible S l u v → primalObj c v ≤ primalObj c w := by
  obtain ⟨w, hw, hmax⟩ := (isCompact_fluxPolytope S l u).exists_isMaxOn (f := primalObj c) h
    (by unfold primalObj dotProduct; fun_prop)
  exact ⟨w, hw, fun _ hv => hmax hv⟩

omit [Fintype ι] in
/-- The polar inequalities for the dual cone put the negated normal in a scaled
primal box. At positive scale we can divide by it; at zero scale the box is {0}. -/
private theorem scaled_box_bound {d : κ → ℝ} {r M : ℝ}
    (hr : 0 ≤ r) (hs : S *ᵥ d = 0)
    (hu : ∀ j, 0 ≤ d j + u j * r) (hl : ∀ j, d j + l j * r ≤ 0)
    (hmax : ∀ v, PrimalFeasible S l u v → primalObj c v ≤ M) :
    0 ≤ d ⬝ᵥ c + r * M := by
  rcases hr.eq_or_lt with he | hpos
  · subst r
    have hz : d = 0 := funext fun j =>
      le_antisymm (by simpa using hl j) (by simpa using hu j)
    simp [hz]
  · let w := r⁻¹ • (-d)
    have hw (j) : w j = -d j / r := by simp [w, div_eq_inv_mul]
    have hp : PrimalFeasible S l u w := by
      refine ⟨by simp [w, mulVec_smul, mulVec_neg, hs], fun j => ?_, fun j => ?_⟩
      · rw [hw, le_div_iff₀ hpos]
        linarith [hl j]
      · rw [hw, div_le_iff₀ hpos]
        linarith [hu j]
    have h := hmax w hp
    rw [primalObj, show w = r⁻¹ • (-d) from rfl, dotProduct_smul, smul_eq_mul,
      dotProduct_neg, dotProduct_comm c d, ← div_eq_inv_mul, div_le_iff₀ hpos] at h
    linarith [mul_comm M r]

private theorem exists_dual_le {M : ℝ}
    (hmax : ∀ v, PrimalFeasible S l u v → primalObj c v ≤ M) :
    ∃ y α β, DualFeasible S c y α β ∧ dualObj l u α β ≤ M := by
  classical
  -- The first row block enforces stationarity. The final row adds a
  -- nonnegative slack to the dual objective to reach the given bound M.
  let Y := fromRows Sᵀ (0 : Matrix Unit ι ℝ)
  let B (a : κ → ℝ) := fromRows (1 : Matrix κ κ ℝ) (replicateRow Unit a)
  let T := fromRows (0 : Matrix κ Unit ℝ) (1 : Matrix Unit Unit ℝ)
  let A := fromCols (fromCols Y (-Y)) (fromCols (fromCols (B u) (-(B l))) T)
  let b : κ ⊕ Unit → ℝ := Sum.elim c (fun _ => M)
  obtain ⟨z, hz, he⟩ := (Farkas.farkas_eq A b).2 (by
    intro p h
    let d : κ → ℝ := p ∘ Sum.inl
    let r := p (.inr ())
    have hY : Yᵀ *ᵥ p = S *ᵥ d := by simp [Y, d, transpose_fromRows]
    have hB (a : κ → ℝ) (j) : ((B a)ᵀ *ᵥ p) j = d j + a j * r := by
      simp only [B, transpose_fromRows, fromCols_mulVec, transpose_one, one_mulVec, Pi.add_apply]
      simp [d, r, mulVec, dotProduct]
    have hT : (Tᵀ *ᵥ p) () = r := by simp [T, r, transpose_fromRows]
    simp only [A, transpose_fromCols, fromRows_mulVec, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      transpose_neg, neg_mulVec, Pi.neg_apply, neg_nonneg, hY, hB] at h
    have hs : S *ᵥ d = 0 := funext fun i => le_antisymm (h.1.2 i) (h.1.1 i)
    have hr : 0 ≤ r := hT ▸ h.2.2 ()
    simpa [b, dotProduct, Fintype.sum_sum_type, d, r] using
      scaled_box_bound hr hs h.2.1.1 h.2.1.2 hmax)
  let yPos : ι → ℝ := fun i => z (.inl (.inl i))
  let yNeg : ι → ℝ := fun i => z (.inl (.inr i))
  let upper : κ → ℝ := fun j => z (.inr (.inl (.inl j)))
  let lower : κ → ℝ := fun j => z (.inr (.inl (.inr j)))
  have top (j : κ) := congrFun he (.inl j)
  have bot := congrFun he (.inr ())
  simp only [A, fromCols_mulVec, neg_mulVec, Pi.add_apply, Pi.neg_apply, Y, B, T,
    fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, one_mulVec, zero_mulVec, Pi.zero_apply,
    b, replicateRow_mulVec_eq_const, Function.const_apply] at top bot
  refine ⟨yPos - yNeg, upper, lower, ⟨?_, fun j => hz _, fun j => hz _⟩, ?_⟩
  · ext j
    rw [Pi.sub_apply, Pi.add_apply, mulVec_sub, Pi.sub_apply]
    simpa [sub_eq_add_neg, add_assoc, yPos, yNeg, upper, lower, Function.comp_def] using top j
  · change u ⬝ᵥ upper - l ⬝ᵥ lower ≤ M
    change 0 + -0 + (u ⬝ᵥ upper + -(l ⬝ᵥ lower) + z (.inr (.inr ()))) = M at bot
    linarith [hz (.inr (.inr ()))]

theorem fba_strong_duality (c : κ → ℝ) (h : (fluxPolytope S l u).Nonempty) :
    ∃ w y α β, PrimalFeasible S l u w ∧
      (∀ v, PrimalFeasible S l u v → primalObj c v ≤ primalObj c w) ∧
      DualFeasible S c y α β ∧
      (∀ y' α' β', DualFeasible S c y' α' β' → dualObj l u α β ≤ dualObj l u α' β') ∧
      primalObj c w = dualObj l u α β ∧
      ∀ j, α j * (u j - w j) = 0 ∧ β j * (w j - l j) = 0 := by
  obtain ⟨w, hw, hmax⟩ := exists_fba_primal_optimal c h
  obtain ⟨y, α, β, hd, hle⟩ := exists_dual_le hmax
  have he := le_antisymm (fba_weak_duality hw hd) hle
  exact ⟨w, y, α, β, hw, hmax, hd, fun _ _ _ hd' => hle.trans (fba_weak_duality hw hd'),
    he, (fba_complementary_slackness_iff hw hd).mp he⟩

section Trajectory

variable {I : Set ℝ} {t₀ : ℝ} {x : ℝ → ι → ℝ} {v : ℝ → κ → ℝ}

theorem conserved_pool_invariant (hI : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hode : ∀ t ∈ I, HasDerivWithinAt x (S *ᵥ v t) I t)
    (hy : y ∈ Stoichiometry.conservationSubspace S) :
    ∀ t ∈ I, dotProduct y (x t) = dotProduct y (x t₀) := by
  have hd (t) (ht : t ∈ I) : HasDerivWithinAt (fun s => y ⬝ᵥ x s) 0 I t := by
    have hz : y ⬝ᵥ (S *ᵥ v t) = 0 :=
      Stoichiometry.dotProduct_eq_zero_of_mem_conservationSubspace hy ⟨v t, rfl⟩
    rw [← hz]
    exact HasDerivWithinAt.fun_sum fun i _ => (hasDerivWithinAt_pi.mp (hode t ht) i).const_mul (y i)
  intro t ht
  simpa [sub_eq_zero] using hI.norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0) (by simp) ht₀ ht

theorem conserved_pool_species_upper_bound (hI : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hode : ∀ t ∈ I, HasDerivWithinAt x (S *ᵥ v t) I t)
    (hx_nonneg : ∀ t ∈ I, ∀ j, 0 ≤ x t j) (hy : y ∈ Stoichiometry.conservationSubspace S)
    (hy_nonneg : ∀ j, 0 ≤ y j) {i : ι} (hy_pos : 0 < y i) :
    ∀ t ∈ I, x t i ≤ dotProduct y (x t₀) / y i := by
  intro t ht
  rw [le_div_iff₀ hy_pos, mul_comm, ← conserved_pool_invariant hI ht₀ hode hy t ht]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hy_nonneg j) (hx_nonneg t ht j))
    (Finset.mem_univ i)

variable {N : Stoichiometry.StoichMatrix ι κ}

theorem conserved_pool_invariant_castReal (hI : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hode : ∀ t ∈ I, HasDerivWithinAt x (Stoichiometry.castReal N *ᵥ v t) I t)
    (hy : y ∈ Stoichiometry.conservationSubspace (Stoichiometry.castReal N)) :
    ∀ t ∈ I, dotProduct y (x t) = dotProduct y (x t₀) :=
  conserved_pool_invariant hI ht₀ hode hy

theorem conserved_pool_species_upper_bound_castReal (hI : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hode : ∀ t ∈ I, HasDerivWithinAt x (Stoichiometry.castReal N *ᵥ v t) I t)
    (hx_nonneg : ∀ t ∈ I, ∀ j, 0 ≤ x t j)
    (hy : y ∈ Stoichiometry.conservationSubspace (Stoichiometry.castReal N))
    (hy_nonneg : ∀ j, 0 ≤ y j) {i : ι} (hy_pos : 0 < y i) :
    ∀ t ∈ I, x t i ≤ dotProduct y (x t₀) / y i :=
  conserved_pool_species_upper_bound hI ht₀ hode hx_nonneg hy hy_nonneg hy_pos

theorem element_conservation_along_trajectory {ε : Type*} {E : Stoichiometry.ElementMatrix ε ι}
    (hI : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hode : ∀ t ∈ I, HasDerivWithinAt x (Stoichiometry.castReal N *ᵥ v t) I t)
    (hbal : Stoichiometry.ElementBalanced E N) :
    ∀ t ∈ I, Stoichiometry.castReal E *ᵥ x t = Stoichiometry.castReal E *ᵥ x t₀ := by
  intro t ht
  ext e
  apply conserved_pool_invariant hI ht₀ hode _ t ht
  rw [Stoichiometry.mem_conservationSubspace_iff]
  intro j
  change ∑ i, (E e i : ℝ) * (N i j : ℝ) = 0
  exact_mod_cast hbal e j

end Trajectory
end
end ChemPaperLib.Biochemistry.FBA
