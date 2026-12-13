import Conjectures.Mohar.General.Integrality
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
open Matrix MoharGeneral

namespace MoharExtensions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The fourth-moment contribution associated with a vertex of degree `d`. -/
noncomputable def degreeFourth (d : ℕ) : ℝ := 2 * (d : ℝ)^2 - d
/-- The degree polynomial bounding the sixth-moment contribution of tree-supported walks. -/
noncomputable def degreeSixth (d : ℕ) : ℝ := 5 * (d : ℝ)^3 - 6 * (d : ℝ)^2 + 2 * d

/-- The fourth adjacency moment in excess of the contribution of tree-supported walks. -/
noncomputable def fourthTraceExcess : ℝ :=
  (G.adjMatrix ℝ ^ 4).trace - ∑ v, degreeFourth (G.degree v)

private structure TailCertificate where
  a₀ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  a₃ : ℝ
  a₄ : ℝ
  a₅ : ℝ
  a₆ : ℝ
  threshold : ℝ
  degreeBound : ℝ
  cycleBound : ℝ

private def TailCertificate.eval (p : TailCertificate) (x : ℝ) : ℝ :=
  p.a₀ + p.a₁*x + p.a₂*x^2 + p.a₃*x^3 + p.a₄*x^4 + p.a₅*x^5 + p.a₆*x^6

private noncomputable def TailCertificate.degreeEval (p : TailCertificate) (d : ℕ) : ℝ :=
  p.a₀ + p.a₂*d + p.a₄*degreeFourth d + p.a₆*degreeSixth d

private noncomputable def girthCertificate : TailCertificate :=
  ⟨8547/36992, 17961/36992, 39307/166464, -30763/499392, -7493/176256,
   8713/2996352, 1631/749088, 5/4, 1473553/2996352, 43565/1498176⟩

private noncomputable def sparseCertificate : TailCertificate :=
  ⟨26051/123904, 27503/61952, 27253/123904, -43789/836352, -42539/1115136,
   445/185856, 6425/3345408, 7/5, 1564025/3345408, 2225/92928⟩

private theorem quadratic_nonneg (u v w x : ℝ)
    (hu : 0 < u) (hdisc : 0 ≤ 4*u*w - v^2) : 0 ≤ u*x^2 + v*x + w := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4*u by positivity)
  calc
    0 ≤ (2*u*x + v)^2 + (4*u*w - v^2) := add_nonneg (sq_nonneg _) hdisc
    _ = (u*x^2 + v*x + w) * (4*u) := by ring

private theorem factored_nonneg (u x : ℝ)
    (hu : 0 < u) (hdisc : 0 ≤ 4*u*(1/576) - (-5/3456)^2) :
    0 ≤ (x+3)^2 * (x+1)^2 * (u*(x-3)^2 - (5/3456)*(x-3) + 1/576) := by
  have h := quadratic_nonneg u (-5/3456) (1/576) (x-3) hu hdisc
  rw [show u*(x-3)^2 - (5/3456)*(x-3) + 1/576 =
    u*(x-3)^2 + (-5/3456)*(x-3) + 1/576 by ring]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) h

private theorem girth_eval_nonneg (x : ℝ) : 0 ≤ girthCertificate.eval x := by
  convert factored_nonneg (1631/749088) x (by norm_num) (by norm_num) using 1
  unfold TailCertificate.eval girthCertificate
  dsimp
  ring

private theorem sparse_eval_nonneg (x : ℝ) : 0 ≤ sparseCertificate.eval x := by
  convert factored_nonneg (6425/3345408) x (by norm_num) (by norm_num) using 1
  unfold TailCertificate.eval sparseCertificate
  dsimp
  ring

private theorem girth_eval_one_le (x : ℝ) (hx : girthCertificate.threshold ≤ x) :
    1 ≤ girthCertificate.eval x := by
  change (5:ℝ)/4 ≤ x at hx
  have hx₀ : 0 ≤ x := by linarith
  have h : 0 ≤ (x-5/4)*(x-3)^2 *
      (5689/83232 + 14255/249696*x + 14003/749088*x^2 + 1631/749088*x^3) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)) (by positivity)
  rw [show girthCertificate.eval x = 1 + (x-5/4)*(x-3)^2 *
      (5689/83232 + 14255/249696*x + 14003/749088*x^2 + 1631/749088*x^3) from by
    unfold TailCertificate.eval girthCertificate
    dsimp
    ring]
  linarith

private theorem sparse_eval_one_le (x : ℝ) (hx : sparseCertificate.threshold ≤ x) :
    1 ≤ sparseCertificate.eval x := by
  change (7:ℝ)/5 ≤ x at hx
  have hx₀ : 0 ≤ x := by linarith
  have h : 0 ≤ (x-7/5)*(x-3)^2 *
      (69895/1115136 + 171695/3345408*x + 55555/3345408*x^2 + 6425/3345408*x^3) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)) (by positivity)
  rw [show sparseCertificate.eval x = 1 + (x-7/5)*(x-3)^2 *
      (69895/1115136 + 171695/3345408*x + 55555/3345408*x^2 + 6425/3345408*x^3) from by
    unfold TailCertificate.eval sparseCertificate
    dsimp
    ring]
  linarith

omit [DecidableEq V] in
private theorem tail_count {p : TailCertificate} {x : V → ℝ}
    (hpos : ∀ t, 0 ≤ p.eval t) (hmajor : ∀ t, p.threshold ≤ t → 1 ≤ p.eval t)
    (hsum : (∑ i, p.eval (x i)) < (Fintype.card V : ℝ) / 2) :
    2 * Fintype.card {i // p.threshold < x i} < Fintype.card V := by
  classical
  have hle : (Fintype.card {i // p.threshold < x i} : ℝ) ≤ ∑ i, p.eval (x i) := by
    rw [Fintype.card_subtype]
    calc
      _ = ∑ i : V, (if p.threshold < x i then (1 : ℝ) else 0) := by
        simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        split_ifs with h
        · exact hmajor _ h.le
        · exact hpos _
  have h : (2 : ℝ) * (Fintype.card {i // p.threshold < x i} : ℝ) <
      (Fintype.card V : ℝ) := by linarith
  exact_mod_cast h

private theorem upper_median_of_tail [Nonempty V] (s : ℝ)
    (htail : 2 * Fintype.card {i : V // s < eigenvalue G i} < Fintype.card V) :
    (adjHermitian G).eigenvalues₀
      ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩ ≤ s := by
  classical
  let n := Fintype.card V
  let hA := adjHermitian G
  let m : Fin n := ⟨(n-1)/2, by have := Fintype.card_pos (α := V); omega⟩
  let reorder : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  change hA.eigenvalues₀ m ≤ s
  by_contra! h
  let f (j : Fin (m.val + 1)) : {i : V // s < eigenvalue G i} :=
    ⟨reorder ⟨j.val, by have := m.isLt; omega⟩, by
      change s < hA.eigenvalues₀ (reorder.symm (reorder _))
      rw [Equiv.symm_apply_apply]
      exact h.trans_le (hA.eigenvalues₀_antitone (show _ ≤ m from Nat.lt_succ_iff.mp j.isLt))⟩
  have hf : Function.Injective f := by
    intro a b hab
    have he := reorder.injective (congrArg Subtype.val hab)
    exact Fin.ext (congrArg (fun i : Fin n => i.val) he)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, m] at hc
  omega

private theorem median_abs_of_tails [Nonempty V] (s : ℝ)
    (hpos : 2 * Fintype.card {i : V // s < eigenvalue G i} < Fintype.card V)
    (hneg : 2 * Fintype.card {i : V // eigenvalue G i < -s} < Fintype.card V) :
    |(adjHermitian G).eigenvalues₀
        ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ s ∧
    |(adjHermitian G).eigenvalues₀
        ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ s := by
  have hu := upper_median_of_tail G s hpos
  have hl := lower_median_of_neg_tail_lt G (-s) hneg
  have hm := (adjHermitian G).eigenvalues₀_antitone
    (show (⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩ :
      Fin (Fintype.card V)) ≤ ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩
      from Nat.div_le_div_right (Nat.sub_le _ _))
  exact ⟨abs_le.mpr ⟨hl.trans hm, hu⟩, abs_le.mpr ⟨hl, hm.trans hu⟩⟩

private theorem certificate_medians [Nonempty V] (p : TailCertificate) (budget c₅ c₆ : ℝ)
    (hdeg : ∀ v, G.degree v ≤ 4)
    (h3 : (G.adjMatrix ℝ ^ 3).trace = 0)
    (h4 : 0 ≤ fourthTraceExcess G)
    (h5 : (G.adjMatrix ℝ ^ 5).trace = 10*c₅)
    (h6 : (G.adjMatrix ℝ ^ 6).trace ≤
      (∑ v, degreeSixth (G.degree v)) + 18*fourthTraceExcess G + 12*c₆)
    (hc₅ : 0 ≤ c₅) (hc₆ : 0 ≤ c₆)
    (hbudget : c₅ + c₆ ≤ budget * Fintype.card V)
    (hpos : ∀ x, 0 ≤ p.eval x)
    (hmajor : ∀ x, p.threshold ≤ x → 1 ≤ p.eval x)
    (hweight : ∀ d : ℕ, d ≤ 4 → p.degreeEval d ≤ p.degreeBound)
    (ha₆ : 0 ≤ p.a₆) (hSquare : p.a₄ + 18*p.a₆ ≤ 0)
    (h5weight : 10*|p.a₅| ≤ p.cycleBound) (h6weight : 12*p.a₆ ≤ p.cycleBound)
    (hstrict : p.degreeBound + p.cycleBound*budget < 1/2) :
    |(adjHermitian G).eigenvalues₀
        ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ p.threshold ∧
    |(adjHermitian G).eigenvalues₀
        ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ p.threshold := by
  classical
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos (α := V)
  have hweightSum : ∑ v, p.degreeEval (G.degree v) ≤ n*p.degreeBound := by
    calc
      _ ≤ ∑ _v : V, p.degreeBound := Finset.sum_le_sum fun v _ => hweight _ (hdeg v)
      _ = _ := by simp [n]
  have hb : 0 ≤ p.cycleBound := (by positivity : 0 ≤ 10*|p.a₅|).trans h5weight
  have hmass (a : ℝ) (ha : a = 1 ∨ a = -1) :
      ∑ i, p.eval (a * eigenvalue G i) < n/2 := by
    have ha2 : a^2 = 1 := by rcases ha with h|h <;> norm_num [h]
    have ha4 : a^4 = 1 := by rcases ha with h|h <;> norm_num [h]
    have ha6 : a^6 = 1 := by rcases ha with h|h <;> norm_num [h]
    have ha5 : a^5*p.a₅ ≤ |p.a₅| := by
      rcases ha with h|h
      · simpa [h] using le_abs_self p.a₅
      · simpa [h, show (-1 : ℝ)^5 = -1 by norm_num] using neg_le_abs p.a₅
    have hsum : ∑ i, p.eval (a * eigenvalue G i) =
        (∑ v, p.degreeEval (G.degree v)) + p.a₄*fourthTraceExcess G +
          a^5*p.a₅*(10*c₅) +
          p.a₆*((G.adjMatrix ℝ ^ 6).trace - ∑ v, degreeSixth (G.degree v)) := by
      simp only [TailCertificate.eval, TailCertificate.degreeEval, mul_pow,
        ha2, ha4, ha6, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_eigenvalue, sum_eigenvalue_sq, ← trace_adj_pow_eq, h3, h5, fourthTraceExcess]
      ring
    rw [hsum]
    calc
      _ ≤ (∑ v, p.degreeEval (G.degree v)) +
          (p.a₄ + 18*p.a₆)*fourthTraceExcess G +
          (a^5*p.a₅*10)*c₅ + (p.a₆*12)*c₆ := by
        have h := mul_le_mul_of_nonneg_left h6 ha₆
        linarith
      _ ≤ n*p.degreeBound + p.cycleBound*(c₅+c₆) := by
        have hsq := mul_nonpos_of_nonpos_of_nonneg hSquare h4
        have h₅ : a^5*p.a₅*10 ≤ p.cycleBound := by linarith
        have h₅' := mul_le_mul_of_nonneg_right h₅ hc₅
        have h₆' := mul_le_mul_of_nonneg_right h6weight hc₆
        linarith
      _ ≤ (p.degreeBound + p.cycleBound*budget)*n := by
        have h := mul_le_mul_of_nonneg_left hbudget hb
        linarith
      _ < n/2 := by linarith [mul_lt_mul_of_pos_right hstrict hn]
  apply median_abs_of_tails G
  · apply tail_count (p := p) hpos hmajor
    simpa [n] using hmass 1 (Or.inl rfl)
  · have h := tail_count (p := p) (x := fun i => (-1)*eigenvalue G i) hpos hmajor
      (hmass (-1) (Or.inr rfl))
    simpa only [neg_mul, one_mul, lt_neg] using h

section MedianBounds

variable [Nonempty V]

/-- The 5/4 median bound in terms of the adjacency moments implied by girth at least seven. -/
theorem mohar_d4_median_abs_le_five_fourths_of_traces
    (hdeg : ∀ v, G.degree v ≤ 4)
    (h3 : (G.adjMatrix ℝ ^ 3).trace = 0)
    (h4 : (G.adjMatrix ℝ ^ 4).trace = ∑ v, degreeFourth (G.degree v))
    (h5 : (G.adjMatrix ℝ ^ 5).trace = 0)
    (h6 : (G.adjMatrix ℝ ^ 6).trace ≤ ∑ v, degreeSixth (G.degree v)) :
    |(adjHermitian G).eigenvalues₀
        ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ 5/4 ∧
    |(adjHermitian G).eigenvalues₀
        ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ 5/4 := by
  have hzero : fourthTraceExcess G = 0 := by simp [fourthTraceExcess, h4]
  apply certificate_medians G girthCertificate 0 0 0 hdeg h3
    (by simp [hzero]) (by simpa using h5) (by simpa [hzero] using h6)
    (by norm_num) (by norm_num) (by norm_num) girth_eval_nonneg girth_eval_one_le
  · intro d hd
    interval_cases d <;> norm_num [girthCertificate, TailCertificate.degreeEval, degreeFourth, degreeSixth]
  all_goals norm_num [girthCertificate]

end MedianBounds

open SimpleGraph SimpleGraph.Walk Finset

section Girth

private abbrev adj := G.adjMatrix ℝ
private abbrev deg (v : V) : ℝ := G.degree v

private def internal₂ (x y : V) : Finset V :=
  (G.neighborFinset x).filter fun i => G.Adj i y ∧ x ≠ y

private def internal₃ (x y : V) : Finset (V × V) :=
  ((G.neighborFinset x) ×ˢ (G.neighborFinset y)).filter
    fun ij => G.Adj ij.1 ij.2 ∧ ij.1 ≠ y ∧ ij.2 ≠ x

private noncomputable def paths₂ (x y : V) : ℝ := (internal₂ G x y).card
private noncomputable def paths₃ (x y : V) : ℝ := (internal₃ G x y).card

private noncomputable def backtrack₂ (x y : V) : ℝ := if x = y then deg G x else 0
private noncomputable def backtrack₃ (x y : V) : ℝ := if G.Adj x y then deg G x + deg G y - 1 else 0

private lemma mem_internal₂ {x y i : V} :
    i ∈ internal₂ G x y ↔ G.Adj x i ∧ G.Adj i y ∧ x ≠ y := by
  simp [internal₂]

private lemma mem_internal₃ {x y : V} {ij : V × V} :
    ij ∈ internal₃ G x y ↔
      G.Adj x ij.1 ∧ G.Adj ij.2 y ∧ G.Adj ij.1 ij.2 ∧ ij.1 ≠ y ∧ ij.2 ≠ x := by
  simp [internal₃, and_assoc, G.adj_comm y ij.2]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma no_triangle_of_girth
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length)
    {x i j : V} (hi : G.Adj x i) (hj : G.Adj i j) (hx : G.Adj j x) : False := by
  let c : G.Walk x x := .cons hi (.cons hj hx.toWalk)
  have hc : c.IsCycle := by
    apply isCycle_iff_isPath_tail_and_le_length.mpr
    simp [c, Adj.toWalk, hi.ne.symm, hj.ne, hx.ne]
  have h := hg c hc
  simp [c] at h

omit [Fintype V] [DecidableRel G.Adj] in
private lemma short_paths_eq
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length)
    {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length ≤ 6) : p = q := by
  by_contra hne
  obtain ⟨_, _, _, c, hc, hlen'⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have := hg c hc
  omega

private lemma internal₂_path {x y i : V} (hi : i ∈ internal₂ G x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 ∧ p.support = [x, i, y] := by
  obtain ⟨hxi, hiy, hxy⟩ := (mem_internal₂ G).mp hi
  refine ⟨.cons hxi hiy.toWalk, ?_, by simp, by simp [Adj.toWalk]⟩
  simp [Adj.toWalk, hxi.ne, hiy.ne, hxy]

private lemma internal₃_path
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length)
    {x y : V} {ij : V × V} (hm : ij ∈ internal₃ G x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = 3 ∧ p.support = [x, ij.1, ij.2, y] := by
  obtain ⟨hxi, hjy, hij, hiy, hjx⟩ := (mem_internal₃ G).mp hm
  have hxy : x ≠ y := fun he => no_triangle_of_girth G hg hxi hij (he ▸ hjy)
  refine ⟨.cons hxi (.cons hij hjy.toWalk), ?_, by simp, by simp [Adj.toWalk]⟩
  simp [Adj.toWalk, hxi.ne, hjy.ne, hij.ne, hiy, hjx.symm, hxy]

private lemma paths₂_binary
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) (x y : V) :
    paths₂ G x y = 0 ∨ paths₂ G x y = 1 := by
  have hcard : (internal₂ G x y).card ≤ 1 := card_le_one_iff.mpr fun {i j} hi hj => by
    obtain ⟨p, hp, hpL, hps⟩ := internal₂_path G hi
    obtain ⟨q, hq, hqL, hqs⟩ := internal₂_path G hj
    have he := short_paths_eq G hg hp hq (by omega)
    have hs : p.support = q.support := congrArg Walk.support he
    rw [hps, hqs] at hs
    simpa using hs
  rcases show (internal₂ G x y).card = 0 ∨ (internal₂ G x y).card = 1 by omega with h|h <;>
    simp [paths₂, h]

private lemma paths₃_binary
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) (x y : V) :
    paths₃ G x y = 0 ∨ paths₃ G x y = 1 := by
  have hcard : (internal₃ G x y).card ≤ 1 := card_le_one_iff.mpr fun {i j} hi hj => by
    obtain ⟨p, hp, hpL, hps⟩ := internal₃_path G hg hi
    obtain ⟨q, hq, hqL, hqs⟩ := internal₃_path G hg hj
    have he := short_paths_eq G hg hp hq (by omega)
    have hs : p.support = q.support := congrArg Walk.support he
    rw [hps, hqs] at hs
    simpa [Prod.ext_iff] using hs
  rcases show (internal₃ G x y).card = 0 ∨ (internal₃ G x y).card = 1 by omega with h|h <;>
    simp [paths₃, h]

private lemma paths₂_ne_zero {x y : V} (h : paths₂ G x y ≠ 0) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 := by
  have hs : (internal₂ G x y).Nonempty := card_pos.mp (by
    by_contra! h'
    exact h (by simp [paths₂, show (internal₂ G x y).card = 0 by omega]))
  obtain ⟨i, hi⟩ := hs
  obtain ⟨p, hp, hl, _⟩ := internal₂_path G hi
  exact ⟨p, hp, hl⟩

private lemma paths₃_ne_zero
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length)
    {x y : V} (h : paths₃ G x y ≠ 0) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = 3 := by
  have hs : (internal₃ G x y).Nonempty := card_pos.mp (by
    by_contra! h'
    exact h (by simp [paths₃, show (internal₃ G x y).card = 0 by omega]))
  obtain ⟨ij, hij⟩ := hs
  obtain ⟨p, hp, hl, _⟩ := internal₃_path G hg hij
  exact ⟨p, hp, hl⟩

private lemma two_walks (x y : V) :
    (adj G ^ 2) x y = backtrack₂ G x y + paths₂ G x y := by
  by_cases hxy : x = y
  · subst y
    simp [pow_two, backtrack₂, paths₂, internal₂, G.adjMatrix_mul_self_apply_self]
  · rw [pow_two, G.adjMatrix_mul_apply]
    simp [paths₂, internal₂, hxy, backtrack₂, adj, SimpleGraph.adjMatrix_apply]

private lemma three_walks (x y : V) :
    (adj G ^ 3) x y = backtrack₃ G x y + paths₃ G x y := by
  have hsplit (i : V) (hi : i ∈ G.neighborFinset x) (j : V) (hj : j ∈ G.neighborFinset y) :
      adj G i j = (if i = y then 1 else 0) + (if j = x then 1 else 0) -
        (if i = y ∧ j = x then 1 else 0) +
        (if G.Adj i j ∧ i ≠ y ∧ j ≠ x then 1 else 0) := by
    have hi' := G.mem_neighborFinset x i |>.mp hi
    have hj' := G.mem_neighborFinset y j |>.mp hj
    by_cases hi₀ : i = y <;> by_cases hj₀ : j = x
    · subst i
      subst j
      simp [adj, SimpleGraph.adjMatrix_apply, hj']
    · subst i
      simp [adj, SimpleGraph.adjMatrix_apply, hj', hj₀]
    · subst j
      simp [adj, SimpleGraph.adjMatrix_apply, hi'.symm, hi₀]
    · simp [adj, SimpleGraph.adjMatrix_apply, hi₀, hj₀]
  rw [show adj G ^ 3 = adj G * adj G * adj G by noncomm_ring]
  rw [G.mul_adjMatrix_apply]
  simp_rw [G.adjMatrix_mul_apply]
  rw [Finset.sum_comm]
  have hp : (∑ i ∈ G.neighborFinset x, ∑ j ∈ G.neighborFinset y,
      (if G.Adj i j ∧ i ≠ y ∧ j ≠ x then (1 : ℝ) else 0)) = paths₃ G x y := by
    unfold paths₃ internal₃
    rw [← Finset.sum_product']
    simp
  have hfirst : (∑ i ∈ G.neighborFinset x, ∑ _j ∈ G.neighborFinset y,
      (if i = y then (1 : ℝ) else 0)) = if G.Adj x y then deg G y else 0 := by
    simp only [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.mul_sum, Finset.sum_ite_eq', SimpleGraph.mem_neighborFinset]
    split <;> simp
  have hsecond : (∑ _i ∈ G.neighborFinset x, ∑ j ∈ G.neighborFinset y,
      (if j = x then (1 : ℝ) else 0)) = if G.Adj x y then deg G x else 0 := by
    simp only [Finset.sum_ite_eq', SimpleGraph.mem_neighborFinset, G.adj_comm y x,
      Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    split <;> simp
  have hboth : (∑ i ∈ G.neighborFinset x, ∑ j ∈ G.neighborFinset y,
      (if i = y ∧ j = x then (1 : ℝ) else 0)) = if G.Adj x y then 1 else 0 := by
    by_cases ha : G.Adj x y <;> simp [ite_and, ha, G.adj_comm y x]
  calc
    _ = ∑ i ∈ G.neighborFinset x, ∑ j ∈ G.neighborFinset y,
        ((if i = y then (1 : ℝ) else 0) + (if j = x then 1 else 0) -
        (if i = y ∧ j = x then 1 else 0) +
        (if G.Adj i j ∧ i ≠ y ∧ j ≠ x then 1 else 0)) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsplit i hi j hj
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp, hfirst, hsecond, hboth,
        backtrack₃]
      split <;> simp [add_comm]

omit [DecidableEq V] in
private lemma sum_neighbor_swap (f : V → V → ℝ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, f x y =
      ∑ y, ∑ x ∈ G.neighborFinset y, f x y := by
  simp only [G.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [show ∀ x y, G.Adj x y ↔ G.Adj y x from G.adj_comm]

private lemma two_walk_row_sum (x : V) :
    ∑ y, (adj G ^ 2) x y = ∑ i ∈ G.neighborFinset x, deg G i := by
  simp_rw [pow_two, G.adjMatrix_mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [adj, SimpleGraph.adjMatrix_apply, ← G.neighborFinset_eq_filter]

private lemma two_walk_sum :
    ∑ x, ∑ y, (adj G ^ 2) x y = ∑ x, deg G x ^ 2 := by
  simp_rw [two_walk_row_sum G]
  rw [sum_neighbor_swap G (fun _ i => deg G i)]
  simp [pow_two]

private lemma three_walk_sum :
    ∑ x, ∑ y, (adj G ^ 3) x y =
      ∑ x, ∑ y ∈ G.neighborFinset x, deg G x * deg G y := by
  simp_rw [pow_succ' (adj G) 2, G.adjMatrix_mul_apply]
  have hr (x : V) :
      ∑ y, ∑ i ∈ G.neighborFinset x, (adj G ^ 2) i y =
        ∑ i ∈ G.neighborFinset x, ∑ j ∈ G.neighborFinset i, deg G j := by
    rw [Finset.sum_comm]
    simp_rw [two_walk_row_sum G]
  simp_rw [hr]
  rw [sum_neighbor_swap G (fun _ i => ∑ j ∈ G.neighborFinset i, deg G j)]
  simp [Finset.mul_sum]

private lemma trace_pow_split (j k : ℕ) :
    (adj G ^ (j+k)).trace = ∑ x, ∑ y, (adj G ^ j) x y * (adj G ^ k) x y := by
  rw [pow_add]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [((G.isSymm_adjMatrix (α := ℝ)).pow k).apply y x]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma no_different_short_paths
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length)
    {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length ≤ 6) (hdiff : p.length ≠ q.length) : False :=
  hdiff (congrArg Walk.length (short_paths_eq G hg hp hq hlen))

private lemma paths₂_adj_zero
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length)
    {x y : V} (ha : G.Adj x y) : paths₂ G x y = 0 := by
  by_contra h
  obtain ⟨p, hp, hl⟩ := paths₂_ne_zero G h
  exact no_different_short_paths G hg hp ha.isPath_toWalk (by simp [hl]) (by simp [hl])

private lemma paths₃_adj_zero
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length)
    {x y : V} (ha : G.Adj x y) : paths₃ G x y = 0 := by
  by_contra h
  obtain ⟨p, hp, hl⟩ := paths₃_ne_zero G hg h
  exact no_different_short_paths G hg hp ha.isPath_toWalk (by simp [hl]) (by simp [hl])

private lemma paths₃_diag_zero
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length)
    (x : V) : paths₃ G x x = 0 := by
  by_contra h
  obtain ⟨p, hp, hl⟩ := paths₃_ne_zero G hg h
  exact no_different_short_paths G hg hp IsPath.nil (by simp [hl]) (by simp [hl])

private lemma girth_trace_three
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) :
    (adj G ^ 3).trace = 0 := by
  rw [show (3 : ℕ) = 1+2 by decide, trace_pow_split G]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  rw [pow_one, two_walks G]
  by_cases ha : G.Adj x y
  · simp [backtrack₂, ha.ne, paths₂_adj_zero G hg ha]
  · simp [adj, SimpleGraph.adjMatrix_apply, ha]

private lemma girth_trace_four
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) :
    (adj G ^ 4).trace = ∑ v, degreeFourth (G.degree v) := by
  rw [show (4 : ℕ) = 2+2 by decide, trace_pow_split G]
  simp_rw [← pow_two]
  have hxy (x y : V) : ((adj G ^ 2) x y)^2 =
      (adj G ^ 2) x y + (if x = y then deg G x ^ 2 - deg G x else 0) := by
    by_cases h : x = y
    · subst y
      simp [pow_two, G.adjMatrix_mul_self_apply_self, adj]
    · rw [two_walks G]
      rcases paths₂_binary G hg x y with hb|hb <;> simp [backtrack₂, h, hb]
  simp only [hxy, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [two_walk_sum G, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  unfold degreeFourth deg
  ring

private lemma fourth_trace_excess_nonneg : 0 ≤ fourthTraceExcess G := by
  unfold fourthTraceExcess
  rw [sub_nonneg, show (4 : ℕ) = 2+2 by decide, trace_pow_split G]
  simp_rw [← pow_two]
  have hxy (x y : V) : (adj G ^ 2) x y +
      (if x = y then deg G x ^ 2 - deg G x else 0) ≤ ((adj G ^ 2) x y)^2 := by
    by_cases h : x = y
    · subst y
      simp [pow_two, G.adjMatrix_mul_self_apply_self, adj]
    · rw [two_walks G]
      simp only [backtrack₂, h, ite_false, zero_add, add_zero, paths₂]
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (internal₂ G x y).card
  calc
    _ = ∑ x, ∑ y, ((adj G ^ 2) x y +
        (if x = y then deg G x ^ 2 - deg G x else 0)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [two_walk_sum G, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      unfold degreeFourth deg
      ring
    _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hxy x y

private lemma girth_trace_five
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) :
    (adj G ^ 5).trace = 0 := by
  rw [show (5 : ℕ) = 2+3 by decide, trace_pow_split G]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  rw [two_walks G, three_walks G]
  by_cases heq : x = y
  · subst y
    simp [backtrack₃, paths₃_diag_zero G hg x]
  by_cases ha : G.Adj x y
  · simp [backtrack₂, heq, paths₂_adj_zero G hg ha]
  simp only [backtrack₂, backtrack₃, heq, ha, ite_false, zero_add]
  apply mul_eq_zero.mpr
  by_contra! hh
  obtain ⟨p, hp, hlp⟩ := paths₂_ne_zero G hh.1
  obtain ⟨q, hq, hlq⟩ := paths₃_ne_zero G hg hh.2
  exact no_different_short_paths G hg hp hq (by omega) (by omega)

private lemma girth_trace_six
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) :
    (adj G ^ 6).trace ≤ ∑ v, degreeSixth (G.degree v) := by
  rw [show (6 : ℕ) = 3+3 by decide, trace_pow_split G]
  simp_rw [← pow_two]
  have hxy (x y : V) : ((adj G ^ 3) x y)^2 =
      (adj G ^ 3) x y + (if G.Adj x y then
        (deg G x + deg G y - 1)^2 - (deg G x + deg G y - 1) else 0) := by
    rw [three_walks G]
    by_cases ha : G.Adj x y
    · simp only [backtrack₃, ite_eq_left ha, paths₃_adj_zero G hg ha, add_zero]
      ring
    · rcases paths₃_binary G hg x y with hc|hc <;> simp [backtrack₃, ha, hc]
  simp_rw [hxy, Finset.sum_add_distrib]
  rw [three_walk_sum G, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, ← Finset.sum_add_distrib]
  let f (v : V) : ℝ := (5/2)*deg G v^2 - 3*deg G v + 1
  calc
    _ ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (f x + f y) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      dsimp [f]
      nlinarith [sq_nonneg (deg G x - deg G y)]
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [sum_neighbor_swap G (fun _ y => f y)]
      simp only [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      unfold f degreeSixth deg
      ring

/-- Short cycles are the only obstruction to these tree-walk moment estimates. -/
theorem girth7_adjacency_moments (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) :
    (G.adjMatrix ℝ ^ 3).trace = 0 ∧
    (G.adjMatrix ℝ ^ 4).trace = (∑ v, degreeFourth (G.degree v)) ∧
    (G.adjMatrix ℝ ^ 5).trace = 0 ∧
    (G.adjMatrix ℝ ^ 6).trace ≤ ∑ v, degreeSixth (G.degree v) :=
  ⟨girth_trace_three G hg, girth_trace_four G hg, girth_trace_five G hg, girth_trace_six G hg⟩

/-- Both median eigenvalues of a graph of maximum degree four and girth at least seven
have absolute value at most 5/4. -/
theorem mohar_d4_girth7_median_abs_le_five_fourths [Nonempty V]
    (hdeg : ∀ v, G.degree v ≤ 4)
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) :
    |(adjHermitian G).eigenvalues₀
        ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ 5/4 ∧
    |(adjHermitian G).eigenvalues₀
        ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ 5/4 := by
  obtain ⟨h3, h4, h5, h6⟩ := girth7_adjacency_moments G hg
  exact mohar_d4_median_abs_le_five_fourths_of_traces G hdeg h3 h4 h5 h6

theorem mohar_d4_girth7_median_abs_le_sqrt_two [Nonempty V]
    (hdeg : ∀ v, G.degree v ≤ 4)
    (hg : ∀ {v} (c : G.Walk v v), c.IsCycle → 7 ≤ c.length) :
    |(adjHermitian G).eigenvalues₀
        ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ Real.sqrt 2 ∧
    |(adjHermitian G).eigenvalues₀
        ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ Real.sqrt 2 := by
  have h : (5:ℝ)/4 ≤ Real.sqrt 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  obtain ⟨hu, hl⟩ := mohar_d4_girth7_median_abs_le_five_fourths G hdeg hg
  exact ⟨hu.trans h, hl.trans h⟩

/-- The part of the sixth trace above the degree bound and the square allowance. -/
noncomputable def sixthTraceExcess : ℝ :=
  (G.adjMatrix ℝ ^ 6).trace - (∑ v, degreeSixth (G.degree v)) - 18*fourthTraceExcess G

/-- The 7/5 median bound for a triangle-free adjacency trace and a short-walk budget.
The fifth moment has weight 1/10. The positive part of the sixth-moment excess
over the tree bound and square allowance has weight 1/12. -/
theorem mohar_d4_tf_sparse_cycles_le_seven_fifths [Nonempty V]
    (hdeg : ∀ v, G.degree v ≤ 4)
    (h3 : (G.adjMatrix ℝ ^ 3).trace = 0)
    (hbudget : (G.adjMatrix ℝ ^ 5).trace / 10 + max 0 (sixthTraceExcess G) / 12 ≤
      (4/3 : ℝ)*Fintype.card V) :
    |(adjHermitian G).eigenvalues₀
        ⟨(Fintype.card V - 1)/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ 7/5 ∧
    |(adjHermitian G).eigenvalues₀
        ⟨Fintype.card V/2, by have := Fintype.card_pos (α := V); omega⟩| ≤ 7/5 := by
  have h5 : 0 ≤ (G.adjMatrix ℝ ^ 5).trace := by
    simp only [Matrix.trace, Matrix.diag, G.adjMatrix_pow_apply_eq_card_walk]
    positivity
  have h6 : (G.adjMatrix ℝ ^ 6).trace ≤ (∑ v, degreeSixth (G.degree v)) +
      18*fourthTraceExcess G + 12*(max 0 (sixthTraceExcess G) / 12) := by
    have h := le_max_right 0 (sixthTraceExcess G)
    unfold sixthTraceExcess at *
    linarith
  apply certificate_medians G sparseCertificate (4/3)
    ((G.adjMatrix ℝ ^ 5).trace / 10) (max 0 (sixthTraceExcess G) / 12)
    hdeg h3 (fourth_trace_excess_nonneg G) (by ring) h6
    (by positivity) (div_nonneg (le_max_left _ _) (by norm_num))
    hbudget sparse_eval_nonneg sparse_eval_one_le
  · intro d hd
    interval_cases d <;> norm_num [sparseCertificate, TailCertificate.degreeEval, degreeFourth, degreeSixth]
  all_goals norm_num [sparseCertificate]

end Girth

end MoharExtensions
