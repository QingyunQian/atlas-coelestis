import Conjectures.Mohar.D4.GraphMoments
import Conjectures.Mohar.D4.Integrality
import Conjectures.Mohar.D4.CertificateBounds

open scoped BigOperators
open Classical
namespace MoharD4

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem sum_phi_nonneg (hdeg : ∀ v, G.degree v ≤ 4) :
    0 ≤ ∑ v, phi (eigenvalue G v) := by
  let f := (G.adjMatrix ℤ).charpoly
  have hmon : f.Monic := Matrix.charpoly_monic _
  let realF := f.map (Int.castRingHom ℝ)
  have hc : realF = (G.adjMatrix ℝ).charpoly := int_charpoly_map G
  have hs : realF.Splits := hc.symm ▸ (adjHermitian G).splits_charpoly
  have hr : realF.roots = Finset.univ.val.map (eigenvalue G) := by
    rw [hc, (adjHermitian G).roots_charpoly_eq_eigenvalues,
      RCLike.ofReal_real_eq_id, Function.id_comp]
    rfl
  have hb : ∀ x ∈ realF.roots, |x| ≤ 4 := by
    intro x hx
    rw [hr] at hx
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_eigenvalue_le_four G hdeg v
  have hnet := sum_net_nonneg f hmon hs hb continuous_bounds packet_bounds
  have hlog (i : Fin 5) := sum_logs_nonneg i f hmon hs
  change 0 ≤ (realF.roots.map net).sum at hnet
  rw [hr, Multiset.map_map] at hnet
  have hsum : 0 ≤ ∑ v, net (eigenvalue G v) := hnet
  have hlogs : 0 ≤ ∑ i, weight i * (∑ v, Real.log ((pR i).eval (eigenvalue G v))) := by
    apply Finset.sum_nonneg
    intro i _
    have h := hlog i
    change 0 ≤ (realF.roots.map fun x => Real.log ((pR i).eval x)).sum at h
    rw [hr, Multiset.map_map] at h
    exact mul_nonneg (weight_nonneg i) h
  simp only [net, Finset.sum_sub_distrib] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [← Finset.mul_sum] at hsum
  linarith

private theorem sum_penalty :
    (∑ v : V, if eigenvalue G v < -Real.sqrt 3 then tailPenalty else 0) =
      tailPenalty * (Fintype.card {v : V // eigenvalue G v < -Real.sqrt 3} : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Fintype.card_subtype]

theorem mohar_d4_neg_tail_lt_general [Nonempty V] (hdeg : ∀ v, G.degree v ≤ 4) :
    2 * Fintype.card {v : V // (adjHermitian G).eigenvalues v < -Real.sqrt 3} <
      Fintype.card V := by
  change 2 * Fintype.card {v : V // eigenvalue G v < -Real.sqrt 3} < Fintype.card V
  by_contra! h
  have h0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hN : (Fintype.card V : ℝ) ≤
      2 * (Fintype.card {v : V // eigenvalue G v < -Real.sqrt 3} : ℝ) := by exact_mod_cast h
  have hsum := sum_phi_nonneg G hdeg
  simp only [phi, q, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [sum_eigenvalue, sum_penalty] at hsum
  have htwo := sum_eigenvalue_sq_le G hdeg
  have hfour := sum_eigenvalue_moment_bound G
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hfour
  norm_num [tailPenalty] at hsum
  linarith

theorem mohar_d4_neg_tail_lt {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 4) :
    2 * Fintype.card {i : Fin n // (adjHermitian G).eigenvalues i < -Real.sqrt 3} < n := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_fin] using mohar_d4_neg_tail_lt_general G hdeg

theorem mohar_d4_lower_median_ge_neg_sqrt_three_general [Nonempty V]
    (hdeg : ∀ v, G.degree v ≤ 4) :
    -Real.sqrt 3 ≤ (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  let n := Fintype.card V
  let hA := adjHermitian G
  let ℓ : Fin n := ⟨n / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩
  change -Real.sqrt 3 ≤ hA.eigenvalues₀ ℓ
  by_contra! hbad
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let pen := fun i : Fin n => hA.eigenvalues₀ i < -Real.sqrt 3
  have he : Fintype.card {i // pen i} =
      Fintype.card {v : V // hA.eigenvalues v < -Real.sqrt 3} := by
    apply Fintype.card_congr (reorder.subtypeEquiv _)
    intro i
    change hA.eigenvalues₀ i < -Real.sqrt 3 ↔
      hA.eigenvalues₀ (reorder.symm (reorder i)) < -Real.sqrt 3
    rw [Equiv.symm_apply_apply]
  have hcard := mohar_d4_neg_tail_lt_general G hdeg
  change 2 * Fintype.card {v : V // hA.eigenvalues v < -Real.sqrt 3} < n at hcard
  rw [← he] at hcard
  let shift (j : Fin (n - n / 2)) : Fin n := ⟨n / 2 + j.val, by omega⟩
  let f (j : Fin (n - n / 2)) : {i // pen i} :=
    ⟨shift j, (hA.eigenvalues₀_antitone (show ℓ ≤ shift j from by
      change n / 2 ≤ n / 2 + j.val
      omega)).trans_lt hbad⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have hh := congrArg (fun i : {i // pen i} => i.val.val) hab
    change n / 2 + a.val = n / 2 + b.val at hh
    omega
  have hcount := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at hcount
  omega

/-- The lower of the two central eigenvalues in the nonincreasing spectrum.
This is the degree-four case of Conjecture 6.1 in arXiv:2603.27434. -/
theorem mohar_d4_lower_median_ge_neg_sqrt_three {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 4) :
    -Real.sqrt 3 ≤ (adjHermitian G).eigenvalues₀
      ⟨n / 2, by simpa only [Fintype.card_fin] using Nat.div_lt_self hn (by decide : 1 < 2)⟩ := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  convert mohar_d4_lower_median_ge_neg_sqrt_three_general G hdeg using 2
  exact Fin.ext (by simp)

end MoharD4
