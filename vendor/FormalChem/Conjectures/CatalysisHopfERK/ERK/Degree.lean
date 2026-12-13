import Conjectures.CatalysisHopfERK.ERK.Elimination

namespace CatalysisHopfERK.ERK.Parameters
open Polynomial
noncomputable section

variable {a : Parameters} (ha : a.Valid) (s r c : ℝ)

private theorem degree_of_top {p : ℝ[X]} {k : ℕ} {v : ℝ} (hdeg : p.natDegree ≤ k)
    (hc : p.coeff k = v) (hv : 0 < v) : p.natDegree = k ∧ 0 < p.leadingCoeff := by
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hdeg (hc ▸ hv.ne')
  exact ⟨hd,by rwa [leadingCoeff,hd,hc]⟩

local macro "expand_eliminant" : tactic =>
  `(tactic| unfold eliminant d n alpha beta eta z11 z4 z8 z6 L)

include ha
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem degree_full (hq : 0 < a.rebind) :
    (a.eliminant s r c).natDegree = 7 ∧ 0 < (a.eliminant s r c).leadingCoeff := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  apply degree_of_top (v := (a.a3⁻¹*(a.rebind+a.a2*(a.a7*a.rebind))*a.a12⁻¹)*
    (a.rebind+a.a3⁻¹*(a.rebind+a.a2*(a.a7*a.rebind))))
  · expand_eliminant
    compute_degree
  · expand_eliminant
    compute_degree <;> decide
  · positivity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem degree_zero (hq : a.rebind = 0) :
    (a.eliminant s r c).natDegree = 5 ∧ 0 < (a.eliminant s r c).leadingCoeff := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  apply degree_of_top (v := (a.a1*a.a9*a.a13⁻¹+a.a3⁻¹*(1+a.a2*a.a7)*a.a12⁻¹)*
    (1+a.a3⁻¹*(1+a.a2*a.a7)+a.a1*a.a9))
  · expand_eliminant
    simp only [hq,map_zero,zero_mul,add_zero,mul_one]
    compute_degree
  · expand_eliminant
    simp only [hq,map_zero,zero_mul,add_zero,mul_one]
    compute_degree <;> decide
  · positivity

theorem eval_zero_pos (hr : 0 < r) : 0 < (a.eliminant s r c).eval 0 := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  have halpha : 0 < a.alpha.eval 0 := by simp [alpha,L,z8,z11,z6,shift]; positivity
  have heta : 0 < a.eta.eval 0 := by simp [eta,z11,z8,z6,L,shift]; positivity
  simpa [eliminant,d] using mul_pos (mul_pos heta hr) halpha

theorem negative_root {s r c : ℝ} (hr : 0 < r) :
    ∃ u < 0, (a.eliminant s r c).IsRoot u := by
  have hz := eval_zero_pos ha s r c hr
  have hq : 0 ≤ a.rebind := div_nonneg ha.h8 ha.h13.le
  have h : Odd (a.eliminant s r c).natDegree ∧ 0 < (a.eliminant s r c).leadingCoeff := by
    rcases hq.eq_or_lt with h | h
    · obtain ⟨hd,hc⟩ := degree_zero ha s r c h.symm
      exact ⟨hd ▸ (by decide : Odd 5),hc⟩
    · obtain ⟨hd,hc⟩ := degree_full ha s r c h
      exact ⟨hd ▸ (by decide : Odd 7),hc⟩
  by_contra! hn
  have he := zero_le_negOnePow_mul_eval_of_le_roots_of_leadingCoeff_nonneg
    (P := a.eliminant s r c) (x := 0) (fun y hy => le_of_not_gt (fun h => hn y h hy)) h.2.le
  rw [Int.negOnePow_odd _ (by exact_mod_cast h.1)] at he
  simp at he
  linarith

end
end CatalysisHopfERK.ERK.Parameters
