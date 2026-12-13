import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Spectral
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.TwoSpeciesBoundary

namespace CatalysisHopfERK.FeliuKaihnsa
open ChemPaperLib.Kinetics Matrix Polynomial
noncomputable section

variable {C R E : Type*} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R] [Fintype E]
variable (N : ReactionNetwork (Fin 2) C R)

/-- The three motif channels followed by an arbitrary finite family of X-only channels. -/
structure PlanarPresentation (e : Fin 3 ⊕ E ≃ R) (a b : ℕ) (s p : E → ℕ) : Prop where
  source : ∀ j, N.complexVec (N.source (e j)) =
    Sum.elim ![![a,0],![0,1],![0,1]] (fun l => ![s l,0]) j
  target : ∀ j, N.complexVec (N.target (e j)) =
    Sum.elim ![![0,1],![a,0],![b,0]] (fun l => ![p l,0]) j

variable {N} {e : Fin 3 ⊕ E ≃ R} {a b : ℕ} {s p : E → ℕ}
variable (P : PlanarPresentation N e a b s p)

private def balance {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] (M : ReactionNetwork S C R)
    (F : R → ℝ) (i : S) := ∑ j, F j * M.rxnVec j i

private def moment {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] (M : ReactionNetwork S C R)
    (F : R → ℝ) (i j : S) := ∑ r, F r * M.rxnVec r i * M.complexVec (M.source r) j

private theorem jac_moment {S C R : Type*} [Fintype S] [Fintype C] [Fintype R]
    [DecidableEq S] [DecidableEq C] [DecidableEq R] (M : ReactionNetwork S C R)
    {k : Rates R} {x : S → ℝ} (hx : IsPos x) (i j : S) :
    massActionJac M k x i j = moment M (flux M k x) i j * (x j)⁻¹ := by
  rw [jac_flux _ hx]
  simp only [moment, Finset.sum_mul, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro r _
  ring

private def profile (e : Fin 3 ⊕ E ≃ R) (v t : ℝ) (g : E → ℝ) (r : R) :=
  Sum.elim ![v+t,t,v] g (e.symm r)

private def diagonalTerm (a : ℕ) (s p : E → ℕ) (v : ℝ) (g : E → ℝ) :=
  (∑ l, g l * ((p l : ℝ) - s l) * s l) - a^2*v

include P
private theorem balanceY (F : R → ℝ) : balance N F 1 =
    F (e (.inl 0))-F (e (.inl 1))-F (e (.inl 2)) := by
  rw [balance, ← e.sum_comp]
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ, ReactionNetwork.rxnVec, P.source, P.target]
  ring

private theorem profile_of_balance {F : R → ℝ} (h : balance N F 1 = 0) :
    F = profile e (F (e (.inl 2))) (F (e (.inl 1))) (fun j => F (e (.inr j))) := by
  rw [balanceY P] at h
  funext r
  obtain ⟨j,rfl⟩ := e.surjective r
  cases j with
  | inl i => fin_cases i <;> simp [profile]; linarith
  | inr j => simp [profile]

private theorem profile_balance (v t : ℝ) (g : E → ℝ) (i : Fin 2) :
    balance N (profile e v t g) i = balance N (profile e v 0 g) i := by
  unfold balance
  rw [← e.sum_comp, ← e.sum_comp (fun r => profile e v 0 g r * N.rxnVec r i)]
  fin_cases i <;>
    simp [profile,Fintype.sum_sum_type,Fin.sum_univ_succ,ReactionNetwork.rxnVec,P.source,P.target]; ring

private theorem profile_matrix (v t u w : ℝ) (g : E → ℝ) (i j : Fin 2) :
    moment N (profile e v t g) i j * ![u,w] j =
    planarFull a b (diagonalTerm a s p v g) u w v t i j := by
  unfold moment
  rw [← e.sum_comp]
  fin_cases i <;> fin_cases j <;>
    simp [profile,Fintype.sum_sum_type,Fin.sum_univ_succ,ReactionNetwork.rxnVec,P.source,P.target,
      planarFull,diagonalTerm] <;> exact Or.inl (by ring)

omit P
private def back (e : Fin 3 ⊕ E ≃ R) := e (.inl 1)
private abbrev cut (N : ReactionNetwork (Fin 2) C R) (e : Fin 3 ⊕ E ≃ R) := removeReaction N (back e)

omit [Fintype E] in
private theorem cut_balance {F : R → ℝ} (hz : F (back e) = 0) (i : Fin 2) :
    balance (cut N e) (fun r => F r.val) i = balance N F i := by
  rw [balance, balance, Fintype.sum_eq_add_sum_subtype_ne (fun r => F r * N.rxnVec r i) (back e)]
  simp only [hz,zero_mul,zero_add]
  rfl

omit [Fintype E] in
private theorem cut_moment {F : R → ℝ} (hz : F (back e) = 0) (i j : Fin 2) :
    moment (cut N e) (fun r => F r.val) i j = moment N F i j := by
  rw [moment, moment, Fintype.sum_eq_add_sum_subtype_ne
    (fun r => F r * N.rxnVec r i * N.complexVec (N.source r) j) (back e)]
  simp only [hz,zero_mul,zero_add]
  rfl

include P
private theorem full_matrix {k : Rates R} {x : Fin 2 → ℝ} (he : N.IsPosEquilibrium k x) :
    let F := flux N k x
    let v := F (e (.inl 2))
    let t := F (back e)
    let g := fun l => F (e (.inr l))
    massActionJac N k x = planarFull a b (diagonalTerm a s p v g) (x 0)⁻¹ (x 1)⁻¹ v t := by
  dsimp only
  have hf := profile_of_balance P (equilibrium_balance _ he 1)
  ext i j
  rw [jac_moment _ he.1]
  conv_lhs => rw [hf]
  convert! profile_matrix P _ _ _ _ _ i j using 1
  fin_cases j <;> rfl

theorem planar_network_containment {k : Rates R} {x : Fin 2 → ℝ} (hk : PosRates k)
    (he : N.IsPosEquilibrium k x) : ∃ k' x', PosRates k' ∧
    (removeReaction N (e (.inl 1))).IsPosEquilibrium k' x' ∧
    (massActionJac (removeReaction N (e (.inl 1))) k' x').charpoly = (massActionJac N k x).charpoly := by
  let F := flux N k x
  let v := F (e (.inl 2))
  let t := F (back e)
  let g := fun j => F (e (.inr j))
  let d := diagonalTerm a s p v g
  have hF (r) : 0 < F r := flux_pos _ hk he.1 r
  have hv : 0 < v := hF _
  have ht : 0 < t := hF _
  obtain ⟨u,w,hu,hw,hpoly⟩ := planar_charpoly_containment a b d _ _ v t
    (inv_pos.mpr (he.1 0)) (inv_pos.mpr (he.1 1)) hv ht
  let G := profile e v 0 g
  let y : Fin 2 → ℝ := ![u⁻¹,w⁻¹]
  have hy : IsPos y := by intro i; fin_cases i <;> simp [y, hu, hw]
  let M := cut N e
  let k' := fun r : {r // r ≠ back e} => G r.val / ChemPaperLib.Kinetics.monomial (M.complexVec (M.source r)) y
  have hm (r) : 0 < ChemPaperLib.Kinetics.monomial (M.complexVec (M.source r)) y :=
    Finset.prod_pos (fun i _ => pow_pos (hy i) _)
  have hz : G (back e) = 0 := by simp [G,back,profile]
  have hg : flux M k' y = fun r => G r.val := by
    funext r
    exact div_mul_cancel₀ _ (hm r).ne'
  have hf : F = profile e v t g := profile_of_balance P (equilibrium_balance _ he 1)
  refine ⟨k',y,?_,⟨hy,?_⟩,?_⟩
  · intro r
    apply div_pos _ (hm r)
    have hne := r.property
    obtain ⟨j,hj⟩ := e.surjective r.val
    rw [← hj] at hne ⊢
    clear hj
    cases j with
    | inl i => fin_cases i <;> simp_all [G,profile,back]
    | inr j => simpa [G,profile,g] using hF (e (.inr j))
  · funext i
    change M.massActionVF k' y i = 0
    rw [ReactionNetwork.massActionVF_apply]
    change balance M (flux M k' y) i = 0
    rw [hg,cut_balance hz, ← profile_balance P v t g, ← hf]
    exact equilibrium_balance _ he i
  · have J : massActionJac M k' y = planarDeleted a b d u w v := by
      ext i j
      rw [jac_moment _ hy,hg,cut_moment hz]
      have hh := profile_matrix P v 0 u w g i j
      fin_cases i <;> fin_cases j <;> simpa [y,G,d,planarFull,planarDeleted] using hh
    rw [show massActionJac (removeReaction N (e (.inl 1))) k' y = _ from J, full_matrix P he]
    exact hpoly

omit [Fintype E] in
private theorem off_diagonal (r : R) (i j : Fin 2) (hne : i ≠ j) :
    0 ≤ N.rxnVec r i * (N.complexVec (N.source r) j : ℝ) := by
  obtain ⟨c,rfl⟩ := e.surjective r
  cases c with
  | inl h => fin_cases h <;> fin_cases i <;> fin_cases j <;>
      simp_all [ReactionNetwork.rxnVec,P.source,P.target]
  | inr l => fin_cases i <;> fin_cases j <;> simp_all [ReactionNetwork.rxnVec,P.source,P.target]

omit P in
private theorem cooperative_spectrum (M : ReactionNetwork (Fin 2) C R)
    (hc : ∀ r i j, i ≠ j → 0 ≤ M.rxnVec r i * (M.complexVec (M.source r) j : ℝ))
    {k : Rates R} {x : Fin 2 → ℝ} (hk : PosRates k) (hx : IsPos x) :
    let J := massActionJac M k x
    0 ≤ J.trace^2-4*J.det ∧ ¬ HasPurelyImaginaryStoichEigenvalue M k x := by
  let J := massActionJac M k x
  have hoff (i j : Fin 2) (hij : i ≠ j) : 0 ≤ J i j := by
    dsimp [J]
    rw [jac_flux _ hx]
    apply Finset.sum_nonneg
    intro r _
    rw [mul_comm (M.rxnVec r i),mul_assoc]
    exact div_nonneg (mul_nonneg (flux_pos M hk hx r).le (hc r i j hij)) (hx j).le
  have hdisc : 0 ≤ J.trace^2-4*J.det := by
    rw [Matrix.trace_fin_two,Matrix.det_fin_two]
    nlinarith [sq_nonneg (J 0 0-J 1 1),mul_nonneg (hoff 0 1 (by decide)) (hoff 1 0 (by decide))]
  refine ⟨hdisc,?_⟩
  rintro ⟨w,hw,hh⟩
  have h := eigen_charpoly M hh
  change (J.map Complex.ofRealHom).charpoly.IsRoot _ at h
  rw [Matrix.charpoly_map,Matrix.charpoly_fin_two] at h
  have ht := CatalysisHopfCertificates.quadratic_imaginary (-J.trace) J.det w hw (by
    simpa [Polynomial.IsRoot,sub_eq_add_neg] using h)
  obtain ⟨htr,hdet⟩ := ht
  simp only [neg_eq_zero] at htr
  rw [htr] at hdisc
  linarith

omit [Fintype E] in
theorem planar_full_spectrum {k : Rates R} {x : Fin 2 → ℝ} (hk : PosRates k) (hx : IsPos x) :
    let J := massActionJac N k x
    0 ≤ J.trace^2-4*J.det ∧ ¬ HasPurelyImaginaryStoichEigenvalue N k x :=
  cooperative_spectrum N (off_diagonal P) hk hx

omit [Fintype E] in
theorem planar_deleted_spectrum {k : Rates {r : R // r ≠ e (.inl 1)}} {x : Fin 2 → ℝ}
    (hk : PosRates k) (hx : IsPos x) :
    let M := removeReaction N (e (.inl 1))
    let J := massActionJac M k x
    0 ≤ J.trace^2-4*J.det ∧ ¬ HasPurelyImaginaryStoichEigenvalue M k x :=
  cooperative_spectrum (removeReaction N (e (.inl 1))) (fun r => off_diagonal P r.val) hk hx

omit P
private abbrev Outside (f r o : R) := {j : R // j ≠ f ∧ j ≠ r ∧ j ≠ o}

private def channelEquiv {f r o : R} (h : f ≠ r ∧ f ≠ o ∧ r ≠ o) :
    Fin 3 ⊕ Outside f r o ≃ R where
  toFun := Sum.elim ![f,r,o] Subtype.val
  invFun j := if hf : j = f then .inl 0 else if hr : j = r then .inl 1 else
    if ho : j = o then .inl 2 else .inr ⟨j,hf,hr,ho⟩
  left_inv := by
    rintro (i | ⟨j,hf,hr,ho⟩)
    · fin_cases i <;> simp [h.1.symm,h.2.1.symm,h.2.2.symm]
    · simp [hf,hr,ho]
  right_inv := by
    intro j
    dsimp only
    split_ifs with hf hr ho <;> simp_all

private theorem motif_presentation {f r o : R} (H : IsIsolatedIntermediateMotif N 1 f r o)
    (channels : OnlyIntermediateChannels N f r o) :
    PlanarPresentation N (channelEquiv H.distinct) (N.complexVec (N.source f) 0)
      (N.complexVec (N.target o) 0) (fun j => N.complexVec (N.source j.val) 0)
      (fun j => N.complexVec (N.target j.val) 0) := by
  have hmid : N.complexVec (N.target f) = ![0,1] := by
    rw [H.intermediate]
    funext i
    fin_cases i <;> decide
  have hS (j : Outside f r o) : N.source j.val ≠ N.target f := by
    intro he
    exact (channels j.val (Or.inl he)).elim j.property.1 (fun h => h.elim j.property.2.1 j.property.2.2)
  have hT (j : Outside f r o) : N.target j.val ≠ N.target f := by
    intro he
    exact (channels j.val (Or.inr he)).elim j.property.1 (fun h => h.elim j.property.2.1 j.property.2.2)
  constructor <;> rintro (i | j)
  · fin_cases i <;> simp [channelEquiv,H.endpoints,hmid]
    funext i; fin_cases i <;> simp [H.absent.1]
  · funext i
    fin_cases i <;> simp [channelEquiv,H.isolated _ (hS j)]
  · fin_cases i <;> simp [channelEquiv,H.endpoints,hmid]
    all_goals funext i; fin_cases i <;> simp [H.absent.1,H.absent.2]
  · funext i
    fin_cases i <;> simp [channelEquiv,H.isolated _ (hT j)]

theorem two_species_containment {f r o : R} (H : IsIsolatedIntermediateMotif N 1 f r o)
    (channels : OnlyIntermediateChannels N f r o)
    {k : Rates R} {x : Fin 2 → ℝ} (hk : PosRates k) (he : N.IsPosEquilibrium k x) :
    ∃ k' x', PosRates k' ∧ (removeReaction N r).IsPosEquilibrium k' x' ∧
      (massActionJac (removeReaction N r) k' x').charpoly = (massActionJac N k x).charpoly :=
  planar_network_containment (motif_presentation H channels) hk he

theorem two_species_full {f r o : R} (H : IsIsolatedIntermediateMotif N 1 f r o)
    (channels : OnlyIntermediateChannels N f r o)
    {k : Rates R} {x : Fin 2 → ℝ} (hk : PosRates k) (hx : IsPos x) :
    let J := massActionJac N k x
    0 ≤ J.trace^2-4*J.det ∧ ¬ HasPurelyImaginaryStoichEigenvalue N k x :=
  planar_full_spectrum (motif_presentation H channels) hk hx

theorem two_species_deleted {f r o : R} (H : IsIsolatedIntermediateMotif N 1 f r o)
    (channels : OnlyIntermediateChannels N f r o)
    {k : Rates {j : R // j ≠ r}} {x : Fin 2 → ℝ} (hk : PosRates k) (hx : IsPos x) :
    let M := removeReaction N r
    let J := massActionJac M k x
    0 ≤ J.trace^2-4*J.det ∧ ¬ HasPurelyImaginaryStoichEigenvalue M k x :=
  planar_deleted_spectrum (motif_presentation H channels) hk hx

end
end CatalysisHopfERK.FeliuKaihnsa
