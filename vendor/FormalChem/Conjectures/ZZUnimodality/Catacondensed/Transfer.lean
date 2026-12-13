import Conjectures.ZZUnimodality.Catacondensed.Merge

namespace ZZCatacondensedUnimod
open ZZBlockGraph ZZUnimodalityProof
noncomputable section

private def full (sl : Slab) (t : ℝ) (s : BranchShape) :=
  if sl.tail then tailF t s else reserve t (ticks sl.a) (total s)
private def avoid (sl : Slab) (t : ℝ) (s : BranchShape) :=
  if sl.tail then tailH t s else reserve t (ticks sl.a) (vacant s)
private def agrees (sl : Slab) (t : ℝ) (s : BranchShape) (r : EnclosureRow) : Prop :=
  inCell sl ⟨r,occupancy t s,excess t s⟩ ∧
    r.large = (if sl.tail && decide (1 < s.exposed.card) then 1 else 0) ∧
    ticks r.fLo ≤ full sl t s ∧ ticks r.hLo ≤ avoid sl t s

private theorem map_sum_mono {α : Type*} (cs : List α) (f g : α → ℝ) (h : ∀ c ∈ cs, f c ≤ g c) :
    (cs.map f).sum ≤ (cs.map g).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact add_le_add (h _ List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem c ha))

private theorem weight_le_half (n : ℕ) : weight n ≤ 1/2 := by
  unfold weight; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private theorem large_cost {s : BranchShape} {r : EnclosureRow}
    (flag : r.large = (if 1 < s.exposed.card then 1 else 0)) :
    weight (s.exposed.card+1) ≤ (if r.large=1 then 1/2 else weight 2) := by
  have p : 0 < s.exposed.card := by
    cases s with
    | leaf | angular | fork => simp [BranchShape.exposed]
    | straight c => simp [BranchShape.exposed,Finset.card_insertNone]
  split
  · exact weight_le_half _
  next h =>
    have sz : s.exposed.card = 1 := by split at flag <;> omega
    rw [sz]

private theorem bucket_costs (L : ℕ) :
    let j := min L 16
    weight (L+1) ≤ (if j=16 then 1/2 else weight (j+1)) ∧
    weight L ≤ (if j=16 then 1/2 else weight j) := by
  dsimp only
  by_cases big : 16 ≤ L
  · simp only [min_eq_right big,ite_true]; exact ⟨weight_le_half _,weight_le_half _⟩
  · simp [min_eq_left (by omega : L ≤ 16),show L ≠ 16 by omega]

private theorem mix_bucket {t p : ℝ} (ht : 0 < t) (hp : p < 1) (L : ℕ) :
    let j := min L 16
    straightU j t p ≤ straightU L t p ∧
    straightU L t p ≤ (if j=16 then 1 else straightU j t p) ∧
    0 ≤ straightU L t p ∧ straightU L t p ≤ 1 := by
  dsimp only
  have nonneg (n : ℕ) : 0 ≤ (n:ℝ)*t*(1-p) := mul_nonneg (by positivity) (sub_nonneg.mpr hp.le)
  have bound : straightU L t p ≤ 1 := by
    unfold straightU; rw [div_le_iff₀ (by linarith [nonneg L])]; linarith
  refine ⟨?_,?_,div_nonneg (nonneg L) (by linarith [nonneg L]),bound⟩
  · unfold straightU
    rw [div_le_div_iff₀ (by linarith [nonneg (min L 16)]) (by linarith [nonneg L])]
    have le : ((min L 16:ℕ):ℝ) ≤ L := by exact_mod_cast min_le_left L 16
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le ht.le) (sub_nonneg.mpr hp.le)]
  · split
    · exact bound
    next h => rw [min_eq_left (by omega : L ≤ 16)]

private def childPoint (t : ℝ) (row : BranchShape → EnclosureRow) (c : BranchShape) : CellPoint :=
  ⟨row c,occupancy t c,excess t c⟩

private theorem tail_transfer {sl : Slab} (kind : sl.tail = true) {t : ℝ} (ht : 0 < t)
    {s cs} (h : AngularNode s cs) (L : ℕ) (row : BranchShape → EnclosureRow)
    (child : ∀ c ∈ cs, agrees sl t c (row c)) (r : EnclosureRow)
    (hh : ticks r.hLo ≤ lowerF (cs.map (childPoint t row)))
    (ff :
      let pts := cs.map (childPoint t row)
      let χ := excess t (grow s L)
      let j := min L 16
      ticks r.fLo ≤ lowerF pts+χ-(10/7)*(if j=16 then 1/2 else weight (j+1)) ∨
      ∃ l a rem, pts = l++a::rem ∧ ticks r.fLo ≤ lowerF (l++rem)+ticks a.row.hLo+a.chi+χ-
        (10/7)*((if a.row.large=1 then 1/2 else weight 2)+(if j=16 then 1/2 else weight j))) :
    ticks r.fLo ≤ full sl t (grow s L) ∧ ticks r.hLo ≤ avoid sl t (grow s L) := by
  obtain ⟨away,direct,alt⟩ := tail_merge h ht L
  obtain ⟨wc,wr⟩ := bucket_costs L
  let f c := ticks (row c).fLo
  have charge c (hc : c ∈ cs) : f c ≤ tailF t c := by simpa [f,full,kind] using (child c hc).2.2.1
  have lower := map_sum_mono cs f (tailF t) charge
  simp only [lowerF,List.map_map,Function.comp_def,childPoint] at hh
  change ticks r.hLo ≤ (cs.map f).sum at hh
  simp only [full,avoid,kind,ite_true]
  refine ⟨?_, hh.trans (lower.trans_eq away.symm)⟩
  rcases ff with direct' | ⟨l,a,rem,split,other⟩
  · simp only [lowerF,List.map_map,Function.comp_def,childPoint] at direct'
    change ticks r.fLo ≤ (cs.map f).sum+_ - _ at direct'
    linarith only [direct,direct',lower,wc]
  · obtain ⟨xs,ys,hcs,hxs,hys⟩ := List.map_eq_append_iff.mp split
    obtain ⟨c,rs,hys',hc,hrem⟩ := List.map_eq_cons_iff.mp hys
    subst ys; subst cs; subst a; subst l; subst rem
    have mem : c ∈ xs++c::rs := by simp
    have small := large_cost (s := c) (r := row c) (by simpa [kind] using (child c mem).2.1)
    have ch := (child c mem).2.2.2
    simp only [avoid,kind,ite_true] at ch
    have lb := map_sum_mono (xs++rs) f (tailF t) (fun u hu => charge u (by
      rcases List.mem_append.mp hu with q|q
      · exact List.mem_append_left _ q
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ q)))
    have ub := alt c mem
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ub lb
    simp only [lowerF,List.map_append,List.sum_append,List.map_map,Function.comp_def,childPoint] at other
    dsimp [f] at lb
    linarith only [other,ch,lb,wr,small,ub]

private theorem variance_transfer {sl : Slab} (kind : sl.tail = false) {t : ℝ} (ht : 0 < t)
    {s cs} (h : AngularNode s cs) (L : ℕ) (row : BranchShape → EnclosureRow)
    (child : ∀ c ∈ cs, agrees sl t c (row c)) (r : EnclosureRow) :
    let A := ticks sl.a
    let p := occupancy t s
    let u := straightU L t p
    let pts := cs.map (childPoint t row)
    let δ := delta pts
    let F := lowerF pts
    let H := lowerH pts
    let R := (1-p)*F+p*(A+H)-p*(1-p)*δ^2
    0 ≤ p → p < 1 → 0 ≤ u → u ≤ 1 → ticks r.hLo ≤ F →
    ticks r.fLo ≤ (1-u)*R+u*(A+F)-u*(1-u)*(1-excess t s)^2 →
    ticks r.fLo ≤ full sl t (grow s L) ∧ ticks r.hLo ≤ avoid sl t (grow s L) := by
  dsimp only
  intro pp pl up ul hh ff
  let F c := reserve t (ticks sl.a) (total c)
  let H c := reserve t (ticks sl.a) (vacant c)
  have hf := map_sum_mono cs (fun c => ticks (row c).fLo) F (fun c hc => by
    simpa [full,kind,F] using (child c hc).2.2.1)
  have hg := map_sum_mono cs (fun c => ticks (row c).hLo) H (fun c hc => by
    simpa [avoid,kind,H] using (child c hc).2.2.2)
  obtain ⟨oe,_,_,_,ea,ra⟩ := angular_state s cs (node_profile h) ht (ticks sl.a)
  rw [← oe] at ra
  obtain ⟨_,_,_,_,es,rs⟩ := straight_state s L ht (ticks sl.a)
  rw [grow_eq_iterate]
  simp only [full,avoid,kind,Bool.false_eq_true,ite_false,es,rs,ea]
  simp only [lowerF,List.map_map,Function.comp_def,childPoint] at hh
  change ticks r.hLo ≤ (cs.map (fun c => ticks (row c).fLo)).sum at hh
  refine ⟨?_,hh.trans hf⟩
  let p := occupancy t s
  let u := straightU L t p
  let d := delta (cs.map (childPoint t row))
  have raw : (1-p)*lowerF (cs.map (childPoint t row))+p*(ticks sl.a+lowerH (cs.map (childPoint t row)))-
      p*(1-p)*d^2 ≤ reserve t (ticks sl.a) (total s) := by
    rw [ra]
    simp only [d,delta,lowerF,lowerH,childPoint,List.map_map,Function.comp_def]
    apply sub_le_sub_right
    exact add_le_add (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr pl.le))
      (mul_le_mul_of_nonneg_left (add_le_add_right hg _) pp)
  apply ff.trans
  simp only [lowerF,childPoint,List.map_map,Function.comp_def] at raw ⊢
  apply sub_le_sub_right
  exact add_le_add (mul_le_mul_of_nonneg_left raw (sub_nonneg.mpr ul))
    (mul_le_mul_of_nonneg_left (add_le_add_right hf _) up)

private theorem occupancy_bounds (s : BranchShape) {t : ℝ} (ht : 0 < t) :
    0 ≤ occupancy t s ∧ occupancy t s < 1 := by
  obtain ⟨vp,tp⟩ := exposed_positive s ht
  have nn : 0 ≤ Z t (s.profile Polynomial.X).2 := by
    rw [partition_sum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg ht.le _)
  unfold occupancy
  constructor
  · apply sub_nonneg.mpr
    rw [div_le_one tp]
    unfold total vacant
    rw [map_add]; linarith
  · linarith only [div_pos vp tp]

private theorem enclosure_state (sl : Slab) (closed : SlabClosed sl) {t : ℝ}
    (ht : 0 < t) (lo : ticks sl.lo ≤ t) (hi : t ≤ ticks sl.hi) (s : BranchShape) :
    ∃ r, agrees sl t s r := by
  classical
  apply angular_induction (P := fun c => ∃ r, agrees sl t c r) _ s
  intro s cs node ih L
  let row (c : BranchShape) := if hc : c ∈ cs then (ih c hc).choose else default
  have child c (hc : c ∈ cs) : agrees sl t c (row c) := by
    simp only [row,dite_eq_left hc]; exact (ih c hc).choose_spec
  let pts := cs.map (childPoint t row)
  let p := occupancy t s
  let u := straightU L t p
  let j : Fin 17 := ⟨min L 16,by omega⟩
  obtain ⟨op,xc,_,_,_,_⟩ := angular_state s cs (node_profile node) ht (ticks sl.a)
  have pe : angularP pts t = p := by simpa [angularP,odds,pts,childPoint,List.map_map,Function.comp_def,p] using op.symm
  have ce : angularP pts t * delta pts = excess t s := by simpa [angularP,odds,delta,pts,childPoint,List.map_map,Function.comp_def] using xc.symm
  have sz := (node_costs node L).1
  obtain ⟨lb,ub,un,uu⟩ := mix_bucket ht (occupancy_bounds s ht).2 L
  obtain ⟨pnew,cnew,_,_,_,_⟩ := straight_state s L ht (ticks sl.a)
  rw [← grow_eq_iterate] at pnew cnew
  change occupancy t (grow s L) = p+(1-p)*u at pnew
  change excess t (grow s L) = excess t s+(1-excess t s)*u at cnew
  have short : pts.length ≤ 2 := by
    simp only [pts,List.length_map]; cases node <;> simp
  have old : ∀ v ∈ pts, inCell sl v := by
    intro v hv
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    exact (child c hc).1
  have step := closed t lo hi pts short old j u
  dsimp only at step
  obtain ⟨r,cell,_,flag,hh,ff⟩ := step (pe ▸ lb) (pe ▸ ub)
  rw [ce,pe,← pnew,← cnew] at cell
  have fl : r.large = (if sl.tail && decide (1 < (grow s L).exposed.card) then 1 else 0) := by
    rw [sz,flag]
    have eq : (0 < j.val) ↔ 1 < L+1 := by dsimp [j]; omega
    by_cases h : 0 < j.val
    · simp [h,eq.mp h]
    · simp [h,mt eq.mpr h]
  refine ⟨r,cell,fl,?_⟩
  cases kind : sl.tail with
  | true =>
    simp only [kind,ite_true,ce,← cnew] at ff
    exact tail_transfer kind ht node L row child r hh ff
  | false =>
    simp only [kind,Bool.false_eq_true,ite_false] at ff
    rw [ce,pe] at ff
    exact variance_transfer kind ht node L row child r (occupancy_bounds s ht).1
      (occupancy_bounds s ht).2 un uu hh ff

theorem certified_variance (cert : BlockEnclosureCertificateHolds) (s : BranchShape) :
    VarianceBands (total s) := by
  intro t A ha
  obtain ⟨slabs,_,_,closed,cover,_⟩ := cert
  obtain ⟨sl,mem,kind,lo,hi,cap⟩ := cover ha
  have ht := (band_bounds ha).1
  obtain ⟨r,ok⟩ := enclosure_state sl (closed sl mem).1 ht lo hi s
  have pos := (closed sl mem).2 r ok.1.1
  have lower := ok.2.2.1
  simp only [full,kind,Bool.false_eq_true,ite_false,reserve] at lower
  have pos' : 0 < ticks r.fLo := by unfold ticks; exact div_pos (by exact_mod_cast pos) (by norm_num)
  have nn : 0 ≤ mean t (total s) := by
    unfold mean; rw [first_sum]
    exact div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.le _)) (by positivity)) (exposed_positive s ht).2.le
  linarith only [lower,pos',mul_le_mul_of_nonneg_right cap nn]

theorem certified_tail_price (cert : BlockEnclosureCertificateHolds) (s : BranchShape) :
    fullCost s < (7/10)*mean (10/3) (total s) := by
  obtain ⟨slabs,_,_,closed,_,sl,mem,kind,lo,hi⟩ := cert
  obtain ⟨r,ok⟩ := enclosure_state sl (closed sl mem).1 (by norm_num : 0 < (10:ℝ)/3) lo hi s
  have pos := (closed sl mem).2 r ok.1.1
  have lower := ok.2.2.1
  simp only [full,kind,ite_true,tailF] at lower
  have pos' : 0 < ticks r.fLo := by unfold ticks; exact div_pos (by exact_mod_cast pos) (by norm_num)
  linarith

end
end ZZCatacondensedUnimod
