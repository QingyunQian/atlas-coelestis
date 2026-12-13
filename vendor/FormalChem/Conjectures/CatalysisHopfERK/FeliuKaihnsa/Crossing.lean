import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Spectral

namespace CatalysisHopfERK.FeliuKaihnsa

open ChemPaperLib.Kinetics Filter Matrix Polynomial
open scoped Topology
noncomputable section

theorem localParameter {f : ℝ → ℝ} {a b c : ℝ} (h : HasStrictDerivAt f c a) (hc : c ≠ 0)
    (hf : f a = b) : ∃ g : ℝ → ℝ, g b = a ∧ HasDerivAt g c⁻¹ b ∧
    ∀ᶠ u in 𝓝 b, f (g u) = u := by
  subst b
  refine ⟨h.localInverse _ _ _ hc, ?_, (h.to_localInverse hc).hasDerivAt, h.eventually_right_inverse hc⟩
  exact (h.eventually_left_inverse hc).self_of_nhds

def pairBranch (a b : ℝ → ℝ) (u : ℝ) : ℂ :=
  (a u : ℂ) + (Real.sqrt (b u - (a u)^2) : ℂ)*Complex.I

theorem pairBranch_spectral {a b : ℝ → ℝ} {u : ℝ} (h : 0 < b u - (a u)^2) :
    pairBranch a b u ≠ 0 ∧
    (pairBranch a b u)^2 - 2*(a u : ℂ)*pairBranch a b u + (b u : ℂ) = 0 := by
  have hs := Real.sq_sqrt h.le
  simp only [pow_two] at hs
  constructor
  · intro hz
    have hi := congrArg Complex.im hz
    simp [pairBranch] at hi
    exact (Real.sqrt_pos.2 h).ne' hi
  · apply Complex.ext <;> simp [pairBranch, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

theorem pairBranch_re (a b : ℝ → ℝ) (u : ℝ) : (pairBranch a b u).re = a u := by simp [pairBranch]

variable {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
  [DecidableEq S] [DecidableEq C] [DecidableEq R] (N : ReactionNetwork S C R)

/-- Unit-frequency crossing for specified rates, equilibrium branch, parameter and slope. -/
def UnitCrossingInFamily (k : ℝ → Rates R) (x : ℝ → S → ℝ) (u slope : ℝ) : Prop :=
  ∃ l : ℝ → ℂ, DifferentiableAt ℝ k u ∧ DifferentiableAt ℝ x u ∧
    DifferentiableAt ℝ l u ∧ l u = Complex.I ∧
    (∀ᶠ m in 𝓝 u, PosRates (k m) ∧ N.IsPosEquilibrium (k m) (x m) ∧
      N.PosCompatClass (x u) (x m) ∧ IsStoichEigenvalue N (k m) (x m) (l m)) ∧
    (((massActionJac N (k u) (x u)).map Complex.ofReal).charpoly.derivative.eval (l u) ≠ 0) ∧
    (∀ z, IsStoichEigenvalue N (k u) (x u) z → z ≠ l u → z ≠ star (l u) → z.re ≠ 0) ∧
    deriv (fun m => (l m).re) u = slope ∧ slope ≠ 0

theorem UnitCrossingInFamily.crossing {k x u slope} (h : UnitCrossingInFamily N k x u slope) :
    HasSimpleHopfCrossing N := by
  obtain ⟨l,hk,hx,hd,hl,he,hp,ho,hs,hn⟩ := h
  exact ⟨k,x,u,1,l,zero_lt_one,hk,hx,hd,by simpa using hl,he,hp,ho,hs.trans_ne hn⟩

theorem crossing_from_factorization {k : ℝ → Rates R} {x : ℝ → S → ℝ}
    {a b d : ℝ → ℝ} {u slope : ℝ}
    (hk : DifferentiableAt ℝ k u) (hx : DifferentiableAt ℝ x u)
    (ha : HasDerivAt a slope u) (hb : DifferentiableAt ℝ b u)
    (ha₀ : a u = 0) (hb₀ : b u = 1) (hs : slope ≠ 0)
    (hthird : d u = 0 → ¬ IsStoichEigenvalue N (k u) (x u) 0)
    (hh : ∀ᶠ m in 𝓝 u, PosRates (k m) ∧ N.IsPosEquilibrium (k m) (x m) ∧
      N.PosCompatClass (x u) (x m) ∧ (massActionJac N (k m) (x m)).charpoly =
        (X-Polynomial.C (d m))*(X^2-Polynomial.C (2*a m)*X+Polynomial.C (b m))) :
    UnitCrossingInFamily N k x u slope := by
  have hpos : 0 < b u - (a u)^2 := by rw [ha₀,hb₀]; norm_num
  have hnear := (hb.continuousAt.sub (ha.continuousAt.pow 2)).eventually (lt_mem_nhds hpos)
  have hbase : pairBranch a b u = Complex.I := by simp [pairBranch,ha₀,hb₀]
  have hchar := hh.self_of_nhds.2.2.2
  have hC : ((massActionJac N (k u) (x u)).map Complex.ofRealHom).charpoly =
      (X-Polynomial.C (d u : ℂ))*(X^2+1) := by rw [Matrix.charpoly_map,hchar]; simp [ha₀,hb₀]
  refine ⟨pairBranch a b,hk,hx,?_,hbase,?_,?_,?_,?_,hs⟩
  · unfold pairBranch
    have hd := ha.differentiableAt
    fun_prop (disch := exact hpos.ne')
  · filter_upwards [hh,hnear] with m hm hp
    obtain ⟨hr,he,hx',hc⟩ := hm
    obtain ⟨hn,hz⟩ := pairBranch_spectral hp
    refine ⟨hr,he,hx',root_isStoich _ he.1 hn ?_⟩
    change (((massActionJac N (k m) (x m)).map Complex.ofRealHom).charpoly).IsRoot _
    rw [Matrix.charpoly_map,hc]
    simp [Polynomial.IsRoot,hz]
  · change (((massActionJac N (k u) (x u)).map Complex.ofRealHom).charpoly.derivative.eval _) ≠ 0
    rw [hC,hbase]
    simp [Polynomial.derivative_mul, Complex.I_sq]
    intro h
    simpa using congrArg Complex.im h
  · intro z he hplus hminus
    have hr := eigen_charpoly _ he
    change (((massActionJac N (k u) (x u)).map Complex.ofRealHom).charpoly).IsRoot z at hr
    rw [hC] at hr
    simp only [Polynomial.IsRoot, eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_one,
      mul_eq_zero, sub_eq_zero] at hr
    rcases hr with rfl | hquad
    · intro h
      change d u = 0 at h
      exact hthird h (by simpa [h] using he)
    · exfalso
      have hf : (z-Complex.I)*(z+Complex.I) = 0 := by
        rw [show (z-Complex.I)*(z+Complex.I) = z^2-Complex.I^2 by ring, Complex.I_sq]
        simpa using hquad
      rcases mul_eq_zero.mp hf with hp | hm
      · exact hplus (hbase ▸ sub_eq_zero.mp hp)
      · apply hminus
        rw [hbase]
        simpa using eq_neg_of_add_eq_zero_left hm
  · simp only [pairBranch_re, ha.deriv]

end
end CatalysisHopfERK.FeliuKaihnsa
