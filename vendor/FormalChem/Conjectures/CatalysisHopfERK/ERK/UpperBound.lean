import Conjectures.CatalysisHopfERK.ERK.Nonphysical
import Conjectures.CatalysisHopfERK.ERK.Stoichiometry

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics Polynomial
noncomputable section

private theorem Parameters.double_factor (a : Parameters) (s r c : ℝ) (hd : a.d.eval r = 0) :
    (X-C r)^2 ∣ a.eliminant s r c := by
  have hn : (a.n r).eval r = 0 := by simpa [Parameters.d,Parameters.n] using hd
  obtain ⟨D,hD⟩ := dvd_iff_isRoot.mpr hd
  obtain ⟨N,hN⟩ := dvd_iff_isRoot.mpr hn
  refine ⟨C c*X*(a.alpha+a.beta)*N + a.eta*D-C s*X*D*N,?_⟩
  rw [Parameters.eliminant,hD,hN]
  ring

private theorem Parameters.branch_sign {a : Parameters} (ha : a.Valid) {s r c u z y : ℝ}
    (hu : 0 < u) (hz : 0 < z) (hc : 0 < c)
    (ht : totals (a.lift u z y) = (s,r*c,c)) : 0 ≤ a.d.eval u*(a.n r).eval u := by
  rw [a.totals_lift ha hu hz] at ht
  simp only [Prod.mk.injEq] at ht
  obtain ⟨_,he,hp⟩ := ht
  have eq : (u*a.B u-a.A u)*z = c*(r*a.B u-a.A u) := by
    linear_combination a.B u*he-a.A u*hp
  obtain ⟨hα,hβ,_⟩ := a.clearing ha hu
  have id : c*(a.d.eval u*(a.n r).eval u) = z*(a.d.eval u)^2 := by
    simp only [Parameters.d,Parameters.n,eval_sub,eval_X,eval_mul,eval_C,hα,hβ]
    linear_combination -(a.L.eval u)^2*(u*a.B u-a.A u)*eq
  exact nonneg_of_mul_nonneg_right (id ▸ mul_nonneg hz.le (sq_nonneg _)) hc

private theorem root_count {p : ℝ[X]} (hp : p ≠ 0) (S : Finset ℝ) {b g : ℝ}
    (hb : b < 0) (hg : 0 < g) (hbr : p.IsRoot b) (hgr : p.IsRoot g)
    (hS : ∀ t ∈ S, 0 < t ∧ p.IsRoot t) (hm : g ∈ S → (X-C g)^2 ∣ p) :
    S.card+2 ≤ p.natDegree := by
  classical
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hgr
  have hq0 : q ≠ 0 := by intro h; simp [hq,h] at hp
  have outside {v} (h : v ≠ g) (hv : p.IsRoot v) : q.IsRoot v := by
    simpa [Polynomial.IsRoot,hq,sub_ne_zero.mpr h] using hv
  have double (h : g ∈ S) : q.IsRoot g := by
    obtain ⟨l,hl⟩ := hm h
    apply dvd_iff_isRoot.mp
    refine ⟨l,mul_left_cancel₀ (X_sub_C_ne_zero g) ?_⟩
    rw [← hq,hl,pow_two,mul_assoc]
  have hcard : (insert b S).card ≤ q.natDegree := by
    apply card_le_degree_of_subset_roots
    intro v hv
    apply (mem_roots hq0).2
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact outside (ne_of_lt (hb.trans hg)) hbr
    · by_cases he : v=g
      · exact he ▸ double (he ▸ hv)
      · exact outside he (hS v hv).2
  have hbS : b ∉ S := fun h => (hS b h).1.asymm hb
  rw [Finset.card_insert_of_notMem hbS] at hcard
  rw [hq,natDegree_mul (X_sub_C_ne_zero _) hq0,natDegree_X_sub_C]
  omega

theorem equilibrium_count {k : Rates (Fin 18)} (hk : Admissible k) {x₀ : State} (hx₀ : IsPos x₀)
    (S : Finset State) (hS : ∀ x ∈ S, IsPos x ∧ paperODE k x = 0 ∧ totals x = totals x₀) :
    S.card+2 ≤ ((effective k).eliminant (totalSubstrate x₀) (totalKinase x₀ / totalPhosphatase x₀)
      (totalPhosphatase x₀)).natDegree := by
  classical
  let a := effective k
  let s := totalSubstrate x₀
  let c := totalPhosphatase x₀
  let r := totalKinase x₀ / c
  let u := fun x : State => x 1 / x 2
  let p := a.eliminant s r c
  have ha : a.Valid := effective_valid hk
  have hs : 0 < s := by dsimp [s,totalSubstrate]; exact add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (hx₀ 0) (hx₀ 3)) (hx₀ 4)) (hx₀ 5)) (hx₀ 6)) (hx₀ 7)) (hx₀ 8)) (hx₀ 9)) (hx₀ 10)) (hx₀ 11)
  have hc : 0 < c := by dsimp [c,totalPhosphatase]; exact add_pos (add_pos (add_pos (hx₀ 2) (hx₀ 3)) (hx₀ 4)) (hx₀ 5)
  have hr : 0 < r := div_pos (by dsimp [totalKinase]; exact add_pos (add_pos (add_pos (hx₀ 1) (hx₀ 6)) (hx₀ 7)) (hx₀ 10)) hc
  have init : totals x₀ = (s,r*c,c) := by dsimp [totals,s,r,c]; rw [div_mul_cancel₀ _ hc.ne']
  have pos {x} (h : x ∈ S) : 0 < u x := div_pos ((hS x h).1 1) ((hS x h).1 2)
  have lift {x} (h : x ∈ S) : x = a.lift (u x) (x 2) (x 4) :=
    a.reconstruct ha (hS x h).1 (kineticRelations_of_ODE hk (hS x h).2.1)
      (div_mul_cancel₀ _ ((hS x h).1 2).ne') (pos h)
  have tot {x} (h : x ∈ S) : totals (a.lift (u x) (x 2) (x 4)) = (s,r*c,c) :=
    (congrArg totals (lift h).symm).trans ((hS x h).2.2.trans init)
  have inj : Set.InjOn u S := by
    intro x hx y hy h
    have htot := (tot hx).trans (tot hy).symm
    rw [h] at htot
    calc x = a.lift (u y) (x 2) (x 4) := h ▸ lift hx
         _ = a.lift (u y) (y 2) (y 4) := a.lift_injective_fixed_totals ha (pos hy)
           ((hS x hx).1 2) ((hS y hy).1 2) ((hS x hx).1 4) ((hS y hy).1 4) htot
         _ = y := (lift hy).symm
  obtain ⟨b,hb,hbr⟩ := a.negative_root ha (s:=s) (c:=c) hr
  obtain ⟨g,hg,hgr,hghost⟩ := a.nonphysical_root (r:=r) ha hs hc
  have hp : p ≠ 0 := by
    intro h
    have hz := a.eval_zero_pos ha s r c hr
    change 0 < p.eval 0 at hz
    simp [h] at hz
  change S.card+2 ≤ p.natDegree
  rw [← Finset.card_image_of_injOn inj]
  apply root_count hp _ hb hg hbr hgr
  · rintro _ ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨pos hx,a.lift_root ha (pos hx) ((hS x hx).1 2) hc (tot hx)⟩
  · intro h
    obtain ⟨x,hx,hg'⟩ := Finset.mem_image.mp h
    rcases hghost with hneg | ⟨rfl,hd⟩
    · exact False.elim (hneg.not_ge (hg' ▸ a.branch_sign ha (pos hx) ((hS x hx).1 2) hc (tot hx)))
    · exact a.double_factor s r c hd

end
end CatalysisHopfERK.ERK
