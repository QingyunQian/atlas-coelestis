import Conjectures.CatalysisHopfERK.ERK.Reduction
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Order

namespace CatalysisHopfERK.ERK.Parameters
open ChemPaperLib.Kinetics Polynomial Matrix
noncomputable section

variable {a : Parameters}

theorem positive_factors (ha : a.Valid) {u : ℝ} (hu : 0 < u) :
    0 < a.A u ∧ 0 < a.B u ∧ 0 < a.H u := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  unfold A B H r4 r11 r6 r8
  exact ⟨by positivity,by positivity,by positivity⟩

theorem totals_lift_of_ne (ha : a.Valid) {u z : ℝ} (hu : 0 < u) (hz : z ≠ 0) (y : ℝ) :
    totals (a.lift u z y) =
    ((a.A u+a.B u)*y+a.H u*y/z,u*z+a.A u*y,z+a.B u*y) := by
  ext <;> dsimp [totals,totalSubstrate,totalKinase,totalPhosphatase,lift,A,B,H] <;>
    field_simp [hu.ne',hz,ha.h10.ne',ha.h11.ne',ha.h12.ne',ha.h13.ne'] <;> ring

theorem totals_lift (ha : a.Valid) {u z : ℝ} (hu : 0 < u) (hz : 0 < z) (y : ℝ) :
    totals (a.lift u z y) =
    ((a.A u+a.B u)*y+a.H u*y/z,u*z+a.A u*y,z+a.B u*y) := totals_lift_of_ne ha hu hz.ne' y

/-- Eliminating z by phosphatase conservation makes the substrate total strictly
increasing in the bound concentration y throughout the physical interval. -/
theorem bound_unique {A B H z w y t : ℝ} (hA : 0 < A) (hB : 0 < B) (hH : 0 < H)
    (hz : 0 < z) (hw : 0 < w) (hy : 0 < y) (ht : 0 < t)
    (hc : z+B*y = w+B*t) (hs : (A+B)*y+H*y/z = (A+B)*t+H*t/w) : y = t := by
  have mono {z w y t : ℝ} (hz : 0 < z) (hw : 0 < w) (hy : 0 < y) (hlt : y < t)
      (hc : z+B*y = w+B*t) : (A+B)*y+H*y/z < (A+B)*t+H*t/w := by
    have hwz : w < z := by nlinarith [mul_pos hB (sub_pos.mpr hlt)]
    apply add_lt_add (mul_lt_mul_of_pos_left hlt (add_pos hA hB))
    exact (div_lt_div_of_pos_left (mul_pos hH hy) hw hwz).trans
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hH) hw)
  exact le_antisymm (le_of_not_gt (fun h => (mono hw hz ht h hc.symm).ne hs.symm))
    (le_of_not_gt (fun h => (mono hz hw hy h hc).ne hs))

theorem lift_injective_fixed_totals (ha : a.Valid) {u z w y t : ℝ}
    (hu : 0 < u) (hz : 0 < z) (hw : 0 < w) (hy : 0 < y) (ht : 0 < t)
    (h : totals (a.lift u z y) = totals (a.lift u w t)) : a.lift u z y = a.lift u w t := by
  rw [totals_lift ha hu hz,totals_lift ha hu hw] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hA,hB,hH⟩ := positive_factors ha hu
  obtain rfl := bound_unique hA hB hH hz hw hy ht h.2.2 h.1
  have := h.2.2
  obtain rfl : z = w := by linarith
  rfl

def shift (a : Parameters) := a.a6/a.a11
def rebind (a : Parameters) := a.a8/a.a13
def L (a : Parameters) : ℝ[X] := (X+C a.shift)*(1+C a.rebind*X)
def z6 (a : Parameters) : ℝ[X] := C (a.a1*a.a9)*(X+C a.shift)
def z8 (a : Parameters) : ℝ[X] := C a.a7*X*(1+C a.rebind*X)
def z4 (a : Parameters) : ℝ[X] := C a.a3⁻¹*(a.L+C a.a2*a.z8)
def z11 (a : Parameters) : ℝ[X] := C a.a5⁻¹*(C a.a1*a.L+C a.a4*a.z6)
def alpha (a : Parameters) := C a.a1*a.L+a.z8+a.z11
def beta (a : Parameters) := a.L+a.z4+a.z6
def eta (a : Parameters) := a.z11*C a.a10⁻¹+a.z8*C a.a11⁻¹+
  X*(a.z6*C a.a13⁻¹+a.z4*C a.a12⁻¹)
def d (a : Parameters) := X*a.beta-a.alpha
def n (a : Parameters) (r : ℝ) := C r*a.beta-a.alpha
def eliminant (a : Parameters) (s r c : ℝ) := C c*X*(a.alpha+a.beta)*(X-C r)*a.n r+
  a.eta*(X-C r)*a.d-C s*X*a.d*a.n r

theorem clearing (ha : a.Valid) {u : ℝ} (hu : 0 < u) :
    a.alpha.eval u = (a.L.eval u)*a.A u ∧ a.beta.eval u = (a.L.eval u)*a.B u ∧
    a.eta.eval u = u*(a.L.eval u)*a.H u := by
  have hm : 0 < 1 + a.rebind*u :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg ha.h8 ha.h13.le) hu.le)
  have hp : 0 < u + a.shift := add_pos hu (div_pos ha.h6 ha.h11)
  have h6 : a.z6.eval u = a.L.eval u * a.r6 u := by
    simp only [z6,L,eval_mul,eval_add,eval_C,eval_X,eval_one,r6]
    rw [show a.a8*u/a.a13 = a.rebind*u by unfold rebind; ring]
    rw [← mul_div_assoc, eq_div_iff hm.ne']
    ring
  have h8 : a.z8.eval u = a.L.eval u * a.r8 u := by
    simp only [z8,L,eval_mul,eval_add,eval_C,eval_X,eval_one,r8]
    change _ = _ * (a.a7*u/(a.shift+u))
    rw [add_comm a.shift u,← mul_div_assoc,eq_div_iff hp.ne']
    ring
  have h4 : a.z4.eval u = a.L.eval u*a.r4 u := by simp [z4,r4,h8]; ring
  have h11 : a.z11.eval u = a.L.eval u*a.r11 u := by simp [z11,r11,h6]; ring
  refine ⟨?_,?_,?_⟩ <;> simp [alpha,beta,eta,A,B,H,h4,h6,h8,h11] <;> field_simp [hu.ne']
  ring

theorem lift_root_of_ne (ha : a.Valid) {u z y s r c : ℝ} (hu : 0 < u) (hz : z ≠ 0) (hc : 0 < c)
    (hs : totals (a.lift u z y) = (s,r*c,c)) : (a.eliminant s r c).IsRoot u := by
  rw [totals_lift_of_ne ha hu hz] at hs
  simp only [Prod.mk.injEq] at hs
  obtain ⟨hs,he,hp⟩ := hs
  have hy : (u*a.B u-a.A u)*y = c*(u-r) := by linear_combination u*hp-he
  have hz' : (u*a.B u-a.A u)*z = c*(r*a.B u-a.A u) := by
    linear_combination a.B u*he-a.A u*hp
  have sub : ((a.A u+a.B u)*y-s)*z+a.H u*y = 0 := by
    field_simp [hz] at hs
    linarith
  have elim : c*(a.A u+a.B u)*(u-r)*(r*a.B u-a.A u)+a.H u*(u-r)*(u*a.B u-a.A u)-
      s*(u*a.B u-a.A u)*(r*a.B u-a.A u) = 0 := by
    apply (mul_left_cancel₀ hc.ne' : ∀ {b d : ℝ}, c*b=c*d → b=d)
    linear_combination (u*a.B u-a.A u)^2 * sub -
      ((a.A u+a.B u)*(u*a.B u-a.A u)*z+a.H u*(u*a.B u-a.A u))*hy -
      ((a.A u+a.B u)*c*(u-r)-s*(u*a.B u-a.A u))*hz'
  obtain ⟨hα,hβ,hη⟩ := clearing ha hu
  simp [Polynomial.IsRoot, eliminant,d,n,hα,hβ,hη]
  linear_combination u*(a.L.eval u)^2*elim

theorem lift_root (ha : a.Valid) {u z y s r c : ℝ} (hu : 0 < u) (hz : 0 < z) (hc : 0 < c)
    (hs : totals (a.lift u z y) = (s,r*c,c)) : (a.eliminant s r c).IsRoot u := lift_root_of_ne ha hu hz.ne' hc hs

end
end CatalysisHopfERK.ERK.Parameters
