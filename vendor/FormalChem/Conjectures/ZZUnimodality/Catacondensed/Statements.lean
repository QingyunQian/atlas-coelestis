import Conjectures.ZZUnimodality.Catacondensed

namespace ZZCatacondensedUnimod.Statements
open Polynomial Set ZZUnimodalityProof ZZUnimodality ZZBlockGraph ZZCatacondensedUnimod
noncomputable section

theorem catacondensed_small_unimodal {H : Finset Cell} (tree : IsCatacondensedTree H)
    (size : H.card ≤ 24) : IsWeaklyUnimodal (zzPoly H) :=
  @ZZCatacondensedUnimod.catacondensed_small_unimodal H tree size

theorem catacondensed_small_no_valley {H : Finset Cell} (tree : IsCatacondensedTree H)
    (size : H.card ≤ 24) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    min ((zzPoly H).coeff i) ((zzPoly H).coeff k) ≤ (zzPoly H).coeff j :=
  @ZZCatacondensedUnimod.catacondensed_small_no_valley H tree size i j k hij hjk

theorem catacondensed_right_half_antitone {H : Finset Cell} (tree : IsCatacondensedTree H)
    (k : ℕ) (h : (zzPoly H).natDegree ≤ 2*k+1) :
    (zzPoly H).coeff (k+1) ≤ (zzPoly H).coeff k :=
  @ZZCatacondensedUnimod.catacondensed_right_half_antitone H tree k h

theorem acene_zzPoly_unimodal (n : ℕ) : IsWeaklyUnimodal (zzPoly (acene n)) :=
  @ZZCatacondensedUnimod.acene_zzPoly_unimodal n

theorem general_catacondensed_zzPoly_unimodal
    (certificate : BlockEnclosureCertificateHolds) (darroch : DarrochModeBound)
    (lvz : LVZGeneralTheorem56) {H : Finset Cell} (tree : IsCatacondensedTree H) :
    IsWeaklyUnimodal (zzPoly H) :=
  @ZZCatacondensedUnimod.general_catacondensed_zzPoly_unimodal certificate darroch lvz H tree

theorem shifted_mean_ratio (P : ℕ[X]) (k : ℕ)
    (den : 0 < (P.comp (X+1)).coeff k) :
    let b := (P.comp (X+1)).coeff
    mean 1 P-k ≤ (k+1 : ℝ)*b (k+1)/b k :=
  @ZZCatacondensedUnimod.shifted_mean_ratio P k den

theorem mean_div_antitone (P : ℕ[X]) (hp : P ≠ 0) {l h : ℝ} (hl : 0 < l)
    (bound : ∀ t ∈ Icc l h, variance t P ≤ mean t P) :
    AntitoneOn (fun t => mean t P/t) (Icc l h) :=
  @ZZCatacondensedUnimod.mean_div_antitone P hp l h hl bound

theorem marked_prefix_upper (P : ℕ[X]) (hp : P ≠ 0)
    (bound : ∀ t ∈ Icc (1:ℝ) (4/3), variance t P ≤ mean t P) :
    mean (4/3) P/4 ≤ mean 1 P/3 :=
  @ZZCatacondensedUnimod.marked_prefix_upper P hp bound

theorem marked_prefix_strict (P : ℕ[X]) (hp : P ≠ 0)
    (bound : ∀ t ∈ Icc (1:ℝ) (4/3), variance t P ≤ mean t P) (k : ℕ)
    (hk : (k+1 : ℝ) ≤ mean (4/3) P/4) :
    (P.comp (X+1)).coeff k < (P.comp (X+1)).coeff (k+1) :=
  @ZZCatacondensedUnimod.marked_prefix_strict P hp bound k hk

theorem product_logConcave (ms : List ℕ) : StrongLogConcave ((ms.map linearFactor).prod) :=
  @ZZCatacondensedUnimod.product_logConcave ms

theorem clique_mark_inclusion_coupling (ms : List ℕ) (k : ℕ)
    (hk : 0 < ((ms.map linearFactor).prod.coeff k))
    (hn : 0 < ((ms.map linearFactor).prod.coeff (k+1))) :
    ∃ c : Marks ms → Marks ms → ℝ, (∀ x y, 0 ≤ c x y) ∧
      (∀ x y, ¬ Nested ms x y → c x y = 0) ∧
      (∀ x, ∑ y, c x y = markMass ms k x/((ms.map linearFactor).prod.coeff k)) ∧
      (∀ y, ∑ x, c x y = markMass ms (k+1) y/((ms.map linearFactor).prod.coeff (k+1))) :=
  @ZZCatacondensedUnimod.clique_mark_inclusion_coupling ms k hk hn

theorem clique_partition_rank_ratio {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) {ds}
    (cover : CliquePartition G ds Finset.univ) (k : ℕ) :
    let b := ((ZZUnimodality.indepPoly G).comp (X+1)).coeff
    let v := (comparisonPoly ds).coeff
    b k ≤ v k ∧ b (k+1)*v k ≤ b k*v (k+1) :=
  @ZZCatacondensedUnimod.clique_partition_rank_ratio V inferInstance inferInstance G ds cover k

theorem clique_partition_mode_tail {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) {ds}
    (cover : CliquePartition G ds Finset.univ) (h : ℕ)
    (mode : ∀ j, (comparisonPoly ds).coeff j ≤ (comparisonPoly ds).coeff h)
    (k : ℕ) (hk : h ≤ k) :
    let b := ((ZZUnimodality.indepPoly G).comp (X+1)).coeff
    b (k+1) ≤ b k :=
  @ZZCatacondensedUnimod.clique_partition_mode_tail V inferInstance inferInstance G ds cover h mode k hk

theorem straight_polynomials (s : BranchShape) (L : ℕ) :
    vacant (BranchShape.straight^[L] s) = vacant s ∧
    total (BranchShape.straight^[L] s) = total s + (L:ℕ[X])*X*vacant s :=
  @ZZCatacondensedUnimod.straight_polynomials s L

theorem straight_state (s : BranchShape) (L : ℕ) {t : ℝ} (ht : 0 < t) (A : ℝ) :
    let n := BranchShape.straight^[L] s
    let p := occupancy t s
    let χ := excess t s
    let u := L*t*(1-p)/(1+L*t*(1-p))
    occupancy t n = p+(1-p)*u ∧ excess t n = χ+(1-χ)*u ∧
    mean t (total n) = mean t (total s)+u*(1-χ) ∧
    variance t (total n) = (1-u)*variance t (total s)+u*variance t (vacant s)+u*(1-u)*(1-χ)^2 ∧
    reserve t A (vacant n) = reserve t A (vacant s) ∧
    reserve t A (total n) = (1-u)*reserve t A (total s)+u*(A+reserve t A (vacant s))-u*(1-u)*(1-χ)^2 :=
  @ZZCatacondensedUnimod.straight_state s L t ht A

theorem angular_state (s : BranchShape) (cs : List BranchShape) (node : AngularProfile s cs)
    {t : ℝ} (ht : 0 < t) (A : ℝ) :
    let odds := t*(cs.map (fun c => 1-occupancy t c)).prod
    let p := odds/(1+odds)
    let δ := 1-(cs.map (excess t)).sum
    let H := (cs.map (fun c => reserve t A (total c))).sum
    let J := (cs.map (fun c => reserve t A (vacant c))).sum
    occupancy t s = p ∧ excess t s = p*δ ∧
      mean t (total s) = (cs.map (fun c => mean t (total c))).sum + p*δ ∧
      variance t (total s) = (1-p)*(cs.map (fun c => variance t (total c))).sum +
        p*(cs.map (fun c => variance t (vacant c))).sum + p*(1-p)*δ^2 ∧
      reserve t A (vacant s) = H ∧ reserve t A (total s) = (1-p)*H+p*(A+J)-p*(1-p)*δ^2 :=
  @ZZCatacondensedUnimod.angular_state s cs node t ht A

theorem node_costs {s cs} (h : AngularNode s cs) (L : ℕ) :
    (grow s L).exposed.card = L+1 ∧ awayCost (grow s L) = (cs.map fullCost).sum ∧
    fullCost (grow s L) ≤ weight (L+1)+(cs.map fullCost).sum ∧
    ∀ a ∈ cs, fullCost (grow s L) ≤ weight L+weight (a.exposed.card+1)+
      (cs.map fullCost).sum-fullCost a+awayCost a :=
  @ZZCatacondensedUnimod.node_costs s cs h L

theorem tail_merge {s cs} (h : AngularNode s cs) {t : ℝ} (ht : 0 < t) (L : ℕ) :
    let n := grow s L
    let f := (cs.map (tailF t)).sum
    let χ := excess t n
    tailH t n = f ∧
    f+χ-(10/7)*weight (L+1) ≤ tailF t n ∧
    ∀ a ∈ cs, f-tailF t a+tailH t a+excess t a+χ-
      (10/7)*(weight (a.exposed.card+1)+weight L) ≤ tailF t n :=
  @ZZCatacondensedUnimod.tail_merge s cs h t ht L

theorem rank_boxes_cover {k : ℕ} (hk : k ∈ [1,2,3]) {t : ℝ} (lo : 4/3 ≤ t) (hi : t ≤ 10/3) :
    ∃ b ∈ rankBoxes k, b.Valid ∧ b.k = k ∧ (b.lo:ℝ) ≤ t ∧ t ≤ b.hi :=
  @ZZCatacondensedUnimod.rank_boxes_cover k hk t lo hi

theorem pointwise (b : RankBox) (hv : b.Valid) {t : ℝ} (lo : (b.lo : ℝ) ≤ t)
    (hi : t ≤ b.hi) (i : ℕ) :
    let μ := b.k*t/(t-1)
    (b.numerator i : ℝ)/t^i >
      (b.d : ℝ)*(i-μ) + b.e*(b.A*μ-(i-μ)^2) :=
  @ZZCatacondensedUnimod.RankBox.pointwise b hv t lo hi i

theorem low_rank_real_unimodal_step (P : ℝ[X]) (nn : ∀ i, 0 ≤ P.coeff i)
    {k : ℕ} (hk : k ∈ [1,2,3]) {t : ℝ} (lo : 4/3 ≤ t) (hi : t ≤ 10/3)
    (tune : (t-1)/t*tiltedMean P t = k)
    (varianceBound : ∀ A, ZZUnimodalityProof.band t A → tiltedVariance P t ≤ A*tiltedMean P t) :
    let c := (P.comp (X+1)).coeff
    ∃ b ∈ rankBoxes k, (b.lo:ℝ) ≤ t ∧ t ≤ b.hi ∧ b.Valid ∧
      (b.w:ℝ)*c (k-1)+(1-(b.w:ℝ))*c (k+1) < c k ∧ ¬(c k ≤ c (k-1) ∧ c k ≤ c (k+1)) :=
  @ZZCatacondensedUnimod.low_rank_real_unimodal_step P nn k hk t lo hi tune varianceBound

theorem certified_variance (cert : BlockEnclosureCertificateHolds) (s : BranchShape) :
    VarianceBands (total s) :=
  @ZZCatacondensedUnimod.certified_variance cert s

theorem certified_tail_price (cert : BlockEnclosureCertificateHolds) (s : BranchShape) :
    fullCost s < (7/10)*mean (10/3) (total s) :=
  @ZZCatacondensedUnimod.certified_tail_price cert s

theorem activity_row_moments (P : ℕ[X]) (hp : P ≠ 0) (bands : VarianceBands P) {s : ℝ} {k : ℕ}
    (hs : 1/3 ≤ s) (hs' : s ≤ 7/3) (hk : 4 ≤ k) (tuned : s/(1+s)*mean (1+s) P = k)
    (r : LVZRow) (row : r ∈ lvzRows) (lo : (r.lo:ℝ) ≤ s) (hi : s ≤ (r.hi:ℝ)) :
    RowMoments r P s :=
  @ZZCatacondensedUnimod.activity_row_moments P hp bands s k hs hs' hk tuned r row lo hi

theorem lvz_table_checks :
    lvzRows.length = 55 ∧ (lvzRows.map (fun r => (overlapBands r).length)).sum = 56 ∧
    (lvzRows.map (fun r => r.rates.length)).sum = 275 ∧
    ∀ r ∈ lvzRows,
      (∀ i ∈ overlapBands r,
        (min (1+r.hi) (varianceIntervals i).hi-1)*(varianceIntervals i).cap ≤ r.theta) ∧
      ∀ v ∈ r.rates, v.2*(1+r.lo) ≤ r.lo*(1-v.1) :=
  ZZCatacondensedUnimod.lvz_table_checks

end
end ZZCatacondensedUnimod.Statements
