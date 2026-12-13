import Conjectures.CatalysisHopfERK.ERK.Degree
import Conjectures.CatalysisHopfERK.ERK.NegativeBranch

namespace CatalysisHopfERK.ERK.Parameters
open Polynomial
noncomputable section

/-- The second substrate branch contributes a positive polynomial root. If the
elimination denominator vanishes there, that parameter is the total enzyme ratio. -/
theorem nonphysical_root {a : Parameters} (ha : a.Valid) {s r c : ℝ}
    (hs : 0 < s) (hc : 0 < c) :
    ∃ u, 0 < u ∧ (a.eliminant s r c).IsRoot u ∧
      (a.d.eval u * (a.n r).eval u < 0 ∨ (u=r ∧ a.d.eval r=0)) := by
  obtain ⟨u,hu,hE⟩ := exists_negativeKinase ha hs hc (r*c)
  let z := c*(1-a.negativeFraction s c u)
  let y := a.negativeBound s c u
  obtain ⟨hz,hT⟩ := negativeBranch_totals ha hs hc hu
  change z < 0 at hz
  rw [hE] at hT
  change totals (a.lift u z y) = (s,r*c,c) at hT
  refine ⟨u,hu,lift_root_of_ne ha hu hz.ne hc hT,?_⟩
  rw [totals_lift_of_ne ha hu hz.ne] at hT
  simp only [Prod.mk.injEq] at hT
  obtain ⟨_,he,hp⟩ := hT
  have hy : (u*a.B u-a.A u)*y = c*(u-r) := by linear_combination u*hp-he
  have hzn : (u*a.B u-a.A u)*z = c*(r*a.B u-a.A u) := by linear_combination a.B u*he-a.A u*hp
  obtain ⟨hα,hβ,_⟩ := clearing ha hu
  have hd : a.d.eval u = a.L.eval u*(u*a.B u-a.A u) := by simp [d,hα,hβ]; ring
  have hn : (a.n r).eval u = a.L.eval u*(r*a.B u-a.A u) := by simp [n,hα,hβ]; ring
  have hL : 0 < a.L.eval u := by
    simp only [L,eval_add,eval_X,eval_C,eval_one,eval_mul]
    exact mul_pos (add_pos hu (div_pos ha.h6 ha.h11)) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (div_nonneg ha.h8 ha.h13.le) hu.le))
  by_cases hzero : u*a.B u-a.A u=0
  · have hur : u=r := by rw [hzero,zero_mul] at hy; exact sub_eq_zero.mp ((mul_eq_zero.mp hy.symm).resolve_left hc.ne')
    exact Or.inr ⟨hur,hur ▸ (hd.trans (by rw [hzero,mul_zero]))⟩
  · left
    have hh : c*(a.d.eval u*(a.n r).eval u) = z*(a.L.eval u*(u*a.B u-a.A u))^2 := by
      rw [hd,hn]
      linear_combination -(a.L.eval u)^2*(u*a.B u-a.A u)*hzn
    apply neg_of_mul_neg_right (a:=c) _ hc.le
    rw [hh]
    exact mul_neg_of_neg_of_pos hz (sq_pos_of_ne_zero (mul_ne_zero hL.ne' hzero))

end
end CatalysisHopfERK.ERK.Parameters
