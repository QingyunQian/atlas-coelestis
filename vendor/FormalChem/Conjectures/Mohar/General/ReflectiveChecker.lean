import Conjectures.Mohar.General.ReflectivePolynomials

open Polynomial
open Classical
open scoped BigOperators

namespace MoharGeneral.Reflective

structure LocalData where
  tangent : Bool
  logs : List LogWitness

structure Leaf where
  right : ℚ
  proofData : LocalData

structure Packet where
  coeffs : List ℤ
  weight : ℚ
  roots : List Box
  logs : List (List LogWitness)

structure CertData where
  degree : ℕ
  dual : Dual ℚ
  split : ℚ
  packets : List Packet
  left : List Leaf
  right : List Leaf

private noncomputable def realDual (u : Dual ℚ) : Dual ℝ :=
  ⟨u.a, u.b, u.c, u.e, u.g, u.j, u.h⟩

private def qCoeffs (c : CertData) : List ℚ :=
  let u := c.dual
  [u.a, u.b, u.c + (4 * (c.degree : ℚ) - 1) * (u.e + u.j), u.j - u.g, -u.e - u.j]

private theorem qCoeffs_eval (c : CertData) (x : ℝ) :
    eval x ((qCoeffs c).map (Rat.castHom ℝ)) = (realDual c.dual).q c.degree x := by
  simp [qCoeffs, eval, realDual, Dual.q]
  ring

private abbrev Index (c : CertData) := Fin c.packets.length

private noncomputable def polynomials (c : CertData) : Index c → ℤ[X] :=
  fun i => monicPoly c.packets[i].coeffs

private def weight (c : CertData) (i : Index c) : ℚ := c.packets[i].weight

private noncomputable def rNet (c : CertData) : ℝ → ℝ :=
  net (polynomials c) (fun i => weight c i) (realDual c.dual) c.degree

private def pCoeffs (c : CertData) (i : Index c) : List ℚ :=
  ratCoeffs c.packets[i].coeffs

private noncomputable abbrev pEval (c : CertData) (i : Index c) (x : ℝ) : ℝ :=
  (realPoly c.packets[i].coeffs).eval x

private theorem pCoeffs_eval (c : CertData) (i : Index c) (x : ℝ) :
    eval x ((pCoeffs c i).map (Rat.castHom ℝ)) = pEval c i x :=
  realCoeffs_eval _ _

private def LocalData.log (p : LocalData) (i : ℕ) : LogWitness := p.logs[i]?.getD ⟨0, 0⟩

private def localLogArg (c : CertData) (b : Box) (p : LocalData) (i : Index c) : ℚ :=
  let e := |eval b.mid (pCoeffs c i)|
  if p.tangent then e else e + width b.radius (shift b.mid (pCoeffs c i))

private def checkLocal (c : CertData) (b : Box) (p : LocalData) (skip : Index c → Bool) : Bool :=
  allFin c.packets.length fun i =>
    if skip i then true else
      (!p.tangent || decide (width b.radius (shift b.mid (pCoeffs c i)) < |eval b.mid (pCoeffs c i)|)) &&
      checkLog (localLogArg c b p i) (p.log i)

private def total {R : Type*} [Add R] : List (List R) → List R
  | [] => []
  | s :: ss => add s (total ss)

private theorem eval_total (ss : List (List ℚ)) (z : ℝ) :
    eval z ((total ss).map (Rat.castHom ℝ)) =
      (ss.map fun s => eval z (s.map (Rat.castHom ℝ))).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [total, map_add_series, eval_add, List.map_cons, List.sum_cons, ih]

private def correction (c : CertData) (m : ℚ) (skip : Index c → Bool) (i : Index c) : List ℚ :=
  if skip i then [] else
    (shift m (pCoeffs c i)).map ((-weight c i / eval m (pCoeffs c i)) * ·)

private def localSeries (c : CertData) (b : Box) (p : LocalData) (skip : Index c → Bool) : List ℚ :=
  if p.tangent then
    add (shift b.mid (qCoeffs c)) (total (List.ofFn (correction c b.mid skip)))
  else shift b.mid (qCoeffs c)

private def localLower (c : CertData) (b : Box) (p : LocalData) (skip : Index c → Bool)
    (off : ℚ) : ℚ :=
  eval b.mid (qCoeffs c) + off -
    sumFin c.packets.length (fun i => if skip i then 0 else weight c i * (p.log i).upper) -
    width b.radius (localSeries c b p skip)

private theorem cast_eval (x : ℚ) (cs : List ℚ) :
    ((eval x cs : ℚ) : ℝ) = eval (x : ℝ) (cs.map (Rat.castHom ℝ)) :=
  (eval_map (Rat.castHom ℝ) x cs).symm

private theorem cast_pWidth (c : CertData) (b : Box) (i : Index c) :
    ((width b.radius (shift b.mid (pCoeffs c i)) : ℚ) : ℝ) =
      width (b.radius : ℝ) (shift (b.mid : ℝ) ((pCoeffs c i).map (Rat.castHom ℝ))) := by
  rw [cast_width, map_shift]
  rfl

private theorem pVariation (c : CertData) (b : Box) (i : Index c) {x : ℝ}
    (hx : x ∈ Set.Icc (b.left : ℝ) (b.right : ℝ)) :
    |pEval c i x - pEval c i (b.mid : ℝ)| ≤
      ((width b.radius (shift b.mid (pCoeffs c i)) : ℚ) : ℝ) := by
  simpa only [cast_pWidth, pCoeffs_eval] using
    shift_variation_le (b.abs_sub_mid_le hx) ((pCoeffs c i).map (Rat.castHom ℝ))

private theorem logRatio {x m : ℝ} (h : |x - m| < |m|) :
    Real.log x ≤ Real.log |m| + (x - m) / m := by
  have hm : m ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt h)
  have hd : |(x - m) / m| < 1 := by
    rwa [abs_div, div_lt_one (abs_pos.mpr hm)]
  have hr : 0 < x / m := by
    rw [sub_div, div_self hm, abs_lt] at hd
    linarith
  have hx : x ≠ 0 := by
    intro he
    simp [he] at hr
  have hh := Real.log_le_sub_one_of_pos hr
  rw [Real.log_div hx hm] at hh
  rw [Real.log_abs, sub_div, div_self hm]
  linarith

private theorem corrected_eval (c : CertData) (m : ℚ) (skip : Index c → Bool) (z : ℝ) :
    eval z ((total (List.ofFn (correction c m skip))).map (Rat.castHom ℝ)) =
      ∑ i : Index c, if skip i then 0 else
        (- (weight c i : ℝ) / pEval c i (m : ℝ)) * pEval c i ((m : ℝ) + z) := by
  rw [eval_total, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : skip i = true
  · simp [correction, he, eval]
  · simp only [Function.comp_apply, correction, he, Bool.false_eq_true, ite_false]
    have hmap : ((shift m (pCoeffs c i)).map ((-weight c i / eval m (pCoeffs c i)) * ·)).map
          (Rat.castHom ℝ) =
        ((shift m (pCoeffs c i)).map (Rat.castHom ℝ)).map
          (((-weight c i / eval m (pCoeffs c i) : ℚ) : ℝ) * ·) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, eval_scale, map_shift]
    change _ * eval z (shift (m : ℝ) _) = _
    rw [eval_shift, pCoeffs_eval, Rat.cast_div, Rat.cast_neg, cast_eval, pCoeffs_eval]

private theorem localLower_sound (c : CertData) (b : Box) (p : LocalData) (skip : Index c → Bool)
    (off : ℚ) {x : ℝ} (hx : x ∈ Set.Icc (b.left : ℝ) (b.right : ℝ))
    (hw : ∀ i, 0 ≤ weight c i) (hlocal : checkLocal c b p skip = true)
    (hskip : ∀ i, skip i = true → pEval c i x = 0)
    (hne : ∀ i, skip i = false → pEval c i x ≠ 0)
    (hoff : (realDual c.dual).q c.degree x + (off : ℝ) ≤ (realDual c.dual).phi c.degree x) :
    (localLower c b p skip off : ℝ) ≤ rNet c x := by
  let m : ℝ := b.mid
  let q := (realDual c.dual).q c.degree
  let logSum : ℝ := ∑ i : Index c, if skip i then 0 else (weight c i : ℝ) * ((p.log i).upper : ℝ)
  let correctionSum : ℝ := ∑ i : Index c, if skip i then 0 else (weight c i : ℝ) *
    (if p.tangent then (pEval c i x - pEval c i m) / pEval c i m else 0)
  have hW (i : Index c) : 0 ≤ (weight c i : ℝ) := by exact_mod_cast hw i
  have hlogs : (∑ i : Index c, (weight c i : ℝ) * Real.log (pEval c i x)) ≤ logSum + correctionSum := by
    dsimp only [logSum, correctionSum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    cases hsk : skip i with
    | true => simp [hskip i hsk]
    | false =>
      have hh := allFin_true.mp hlocal i
      simp only [hsk, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hh ⊢
      have hv := pVariation c b i hx
      have hp : |pEval c i x| ≤ |pEval c i m| +
          ((width b.radius (shift b.mid (pCoeffs c i)) : ℚ) : ℝ) := by
        calc
          _ = |pEval c i m + (pEval c i x - pEval c i m)| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right hv _)
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hW i)
      cases ht : p.tangent with
      | false =>
        have ha : (localLogArg c b p i : ℝ) = |pEval c i m| +
            ((width b.radius (shift b.mid (pCoeffs c i)) : ℚ) : ℝ) := by
          simp only [localLogArg, ht, Bool.false_eq_true, ite_false, Rat.cast_add, Rat.cast_abs,
            cast_eval, pCoeffs_eval]
          rfl
        simp only [Bool.false_eq_true, ite_false, add_zero]
        rw [← Real.log_abs (pEval c i x)]
        have hpos := abs_pos.mpr (hne i hsk)
        rw [← ha] at hp
        exact (Real.log_le_log hpos hp).trans (checkLog_sound (hpos.trans_le hp) hh.2)
      | true =>
        have ha : (localLogArg c b p i : ℝ) = |pEval c i m| := by
          simp only [localLogArg, ht, ite_true, Rat.cast_abs, cast_eval, pCoeffs_eval]
          rfl
        have hh' : width b.radius (shift b.mid (pCoeffs c i)) < |eval b.mid (pCoeffs c i)| := by
          simpa [ht] using hh.1
        have hh'' : ((width b.radius (shift b.mid (pCoeffs c i)) : ℚ) : ℝ) < |pEval c i m| := by
          have hh''' : ((width b.radius (shift b.mid (pCoeffs c i)) : ℚ) : ℝ) <
              ((|eval b.mid (pCoeffs c i)| : ℚ) : ℝ) := by exact_mod_cast hh'
          simpa only [Rat.cast_abs, cast_eval, pCoeffs_eval] using hh'''
        have hpos : 0 < (localLogArg c b p i : ℝ) := by
          rw [ha]
          exact (abs_nonneg _).trans_lt (hv.trans_lt hh'')
        exact (logRatio (hv.trans_lt hh'')).trans
          (add_le_add_left (by simpa only [ha] using checkLog_sound hpos hh.2) _)
  have hwidth : q m - q x + correctionSum ≤ ((width b.radius (localSeries c b p skip) : ℚ) : ℝ) := by
    have hvar := (abs_le.mp (variation_le (b.abs_sub_mid_le hx)
      ((localSeries c b p skip).map (Rat.castHom ℝ)))).1
    rw [← cast_width] at hvar
    have hmid : (b.mid : ℝ) + (x - (b.mid : ℝ)) = x := by ring
    have hmid' : (Rat.castHom ℝ) b.mid + (x - (b.mid : ℝ)) = x := hmid
    cases ht : p.tangent with
    | false =>
      simp only [localSeries, ht, Bool.false_eq_true, ite_false, map_shift, eval_shift,
        qCoeffs_eval, hmid', add_zero] at hvar
      simp only [localSeries, ht, Bool.false_eq_true, ite_false]
      change -_ ≤ q x - q m at hvar
      have hz : correctionSum = 0 := by simp [correctionSum, ht]
      linarith
    | true =>
      simp only [localSeries, ht, ite_true, map_add_series, eval_add, corrected_eval, map_shift,
        eval_shift, qCoeffs_eval, hmid, hmid', add_zero] at hvar
      simp only [localSeries, ht, ite_true]
      change -_ ≤
        (q x + ∑ i : Index c, if skip i then 0 else
          (- (weight c i : ℝ) / pEval c i m) * pEval c i x) -
        (q m + ∑ i : Index c, if skip i then 0 else
          (- (weight c i : ℝ) / pEval c i m) * pEval c i m) at hvar
      have hd : (∑ i : Index c, if skip i then 0 else
          (- (weight c i : ℝ) / pEval c i m) * pEval c i x) -
          (∑ i : Index c, if skip i then 0 else
            (- (weight c i : ℝ) / pEval c i m) * pEval c i m) = -correctionSum := by
        rw [← Finset.sum_sub_distrib]
        dsimp only [correctionSum]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases skip i
        · simp [ht]
          ring
        · simp
      linarith
  have hcast : (localLower c b p skip off : ℝ) =
      q m + (off : ℝ) - logSum - ((width b.radius (localSeries c b p skip) : ℚ) : ℝ) := by
    simp only [localLower, sumFin_eq, Rat.cast_sub, Rat.cast_add, cast_eval, qCoeffs_eval]
    congr 2
    dsimp only [logSum]
    rw [Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases skip i <;> simp
  rw [hcast]
  change _ ≤ (realDual c.dual).phi c.degree x - ∑ i : Index c, (weight c i : ℝ) * Real.log (pEval c i x)
  change q x + (off : ℝ) ≤ _ at hoff
  linarith

private def isThreshold (c : CertData) (i : Index c) : Bool :=
  decide (c.packets[i].coeffs = [1 - (c.degree : ℤ), 0])

private def rootOffset (c : CertData) (i : Index c) (b : Box) : ℚ :=
  if isThreshold c i || decide (c.split ≤ b.left) then 0 else -c.dual.h

private def checkPacket (c : CertData) (i : Index c) : Bool :=
  let p := c.packets[i]
  let skip := fun j => decide (j = i)
  let data := fun k : Fin p.roots.length => ⟨false, p.logs[k.val]?.getD []⟩
  checkIsolation c.degree p.coeffs p.roots && checkIrreducible p.coeffs c.degree &&
    allFin p.roots.length (fun k => checkLocal c p.roots[k] (data k) skip) &&
    decide (0 ≤ sumFin p.roots.length (fun k =>
      localLower c p.roots[k] (data k) skip (rootOffset c i p.roots[k])))

private def checkCover (c : CertData) (off : ℚ) (r : ℚ) : ℚ → List Leaf → Bool
  | l, [] => decide (l = r)
  | l, leaf :: rest =>
    let b : Box := ⟨l, leaf.right⟩
    decide (l ≤ leaf.right) &&
      checkLocal c b leaf.proofData (fun _ => false) &&
      decide (0 ≤ localLower c b leaf.proofData (fun _ => false) off) &&
      checkCover c off r leaf.right rest

private def checkScalars (c : CertData) : Bool :=
  let u := c.dual
  decide (0 ≤ u.c ∧ 0 ≤ u.e ∧ 0 ≤ u.g ∧ 0 ≤ u.j ∧ 0 ≤ u.h) &&
  decide (u.j = 0 ∨ c.degree % 2 = 1) && decide (u.objective c.degree < 0) &&
  decide (-(c.degree : ℚ) < c.split ∧ c.split < 0 ∧ c.split ^ 2 < (c.degree : ℚ) - 1) &&
  allFin c.packets.length (fun i => decide (0 ≤ weight c i)) &&
  allFin c.packets.length (fun i =>
    allFin c.packets.length (fun j => decide (i < j → c.packets[i].coeffs ≠ c.packets[j].coeffs)))

/-- Executable certificate checker. Every test uses an integer or rational
comparison, and the proof of acceptance is checked by the Lean kernel. -/
def checkCertificate (c : CertData) : Bool :=
  checkScalars c && allFin c.packets.length (checkPacket c) &&
    checkCover c (-c.dual.h) c.split (-(c.degree : ℚ)) c.left &&
    checkCover c 0 c.degree c.split c.right

private theorem split_sound {c : CertData}
    (h : c.split ^ 2 < (c.degree : ℚ) - 1) :
    -Real.sqrt ((c.degree : ℝ) - 1) < (c.split : ℝ) := by
  have hsq : (-(c.split : ℝ)) ^ 2 < (c.degree : ℝ) - 1 := by
    rw [neg_sq]
    exact_mod_cast h
  linarith [Real.lt_sqrt_of_sq_lt hsq]

private theorem phi_left (c : CertData) (hh : 0 ≤ c.dual.h) (x : ℝ) :
    (realDual c.dual).q c.degree x + ((-c.dual.h : ℚ) : ℝ) ≤
      (realDual c.dual).phi c.degree x := by
  unfold Dual.phi
  rw [Rat.cast_neg]
  have hh' : (0 : ℝ) ≤ (c.dual.h : ℝ) := by exact_mod_cast hh
  split <;> simp only [realDual] <;> linarith

private theorem phi_right (c : CertData) {x : ℝ}
    (h : -Real.sqrt ((c.degree : ℝ) - 1) ≤ x) :
    (realDual c.dual).q c.degree x + ((0 : ℚ) : ℝ) ≤
      (realDual c.dual).phi c.degree x := by
  simp [Dual.phi, not_lt.mpr h]

private theorem rootOffset_sound (c : CertData) (i : Index c) (b : Box) {x : ℝ}
    (hx : x ∈ Set.Icc (b.left : ℝ) (b.right : ℝ)) (hz : pEval c i x = 0)
    (hh : 0 ≤ c.dual.h) (hs : -Real.sqrt ((c.degree : ℝ) - 1) < (c.split : ℝ)) :
    (realDual c.dual).q c.degree x + (rootOffset c i b : ℝ) ≤
      (realDual c.dual).phi c.degree x := by
  by_cases ht : isThreshold c i = true
  · simp only [rootOffset, ht, Bool.true_or, ite_true]
    apply phi_right
    have hcoeff : c.packets[i].coeffs = [1 - (c.degree : ℤ), 0] := of_decide_eq_true ht
    change (realPoly c.packets[i].coeffs).eval x = 0 at hz
    rw [hcoeff] at hz
    have hsq : x ^ 2 = (c.degree : ℝ) - 1 := by
      simp [realPoly, monicPoly] at hz
      nlinarith
    have h := Real.sqrt_nonneg ((c.degree : ℝ) - 1)
    have hs2 := Real.sq_sqrt (show 0 ≤ (c.degree : ℝ) - 1 by rw [← hsq]; positivity)
    have habs : |x| ≤ Real.sqrt ((c.degree : ℝ) - 1) :=
      (sq_le_sq₀ (abs_nonneg _) h).mp (by rw [sq_abs, hs2, hsq])
    exact (abs_le.mp habs).1
  · by_cases hb : c.split ≤ b.left
    · simp only [rootOffset, ht, decide_eq_true hb, Bool.or_true, ite_true]
      exact phi_right c (hs.le.trans ((show (c.split : ℝ) ≤ (b.left : ℝ) by exact_mod_cast hb).trans hx.1))
    · have ht' : isThreshold c i = false := Bool.eq_false_iff.mpr ht
      simpa [rootOffset, ht', hb] using phi_left c hh x

private theorem checkCover_sound (c : CertData) (off r : ℚ) (ls : List Leaf) (l : ℚ)
    (h : checkCover c off r l ls = true) (hn : (l : ℝ) < (r : ℝ) ∨ ls ≠ [])
    (hw : ∀ i, 0 ≤ weight c i)
    (hoff : ∀ x ∈ Set.Icc (l : ℝ) (r : ℝ),
      (realDual c.dual).q c.degree x + (off : ℝ) ≤ (realDual c.dual).phi c.degree x) :
    ∀ x ∈ Set.Icc (l : ℝ) (r : ℝ), (∀ i, pEval c i x ≠ 0) → 0 ≤ rNet c x := by
  induction ls generalizing l with
  | nil =>
    have h' : l = r := of_decide_eq_true h
    simp [h'] at hn
  | cons leaf rest ih =>
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hle, hl⟩, hlow⟩, hrest⟩ := h
    intro x hx hh
    by_cases hb : x ≤ (leaf.right : ℝ)
    · have hlocal := localLower_sound c ⟨l, leaf.right⟩ leaf.proofData (fun _ => false)
        off ⟨hx.1, hb⟩ hw hl (fun _ e => by simp at e) (fun i _ => hh i) (hoff x hx)
      exact (show (0 : ℝ) ≤ ((localLower c ⟨l, leaf.right⟩ leaf.proofData (fun _ => false) off : ℚ) : ℝ)
        by exact_mod_cast hlow).trans hlocal
    · have hlt := lt_of_not_ge hb
      have hset : Set.Icc (leaf.right : ℝ) (r : ℝ) ⊆ Set.Icc (l : ℝ) (r : ℝ) := by
        have hl' : (l : ℝ) ≤ (leaf.right : ℝ) := by exact_mod_cast hle
        exact fun y hy => ⟨hl'.trans hy.1, hy.2⟩
      exact ih leaf.right hrest (Or.inl (hlt.trans_le hx.2))
        (fun y hy => hoff y (hset hy)) x ⟨hlt.le, hx.2⟩ hh

private theorem packet_properties (c : CertData) (h : allFin c.packets.length (checkPacket c) = true) :
    ∀ i, ∃ xs : Fin c.packets[i].roots.length → ℝ,
      (∀ k, xs k ∈ Set.Icc (c.packets[i].roots[k].left : ℝ) (c.packets[i].roots[k].right : ℝ)) ∧
      (realPoly c.packets[i].coeffs).roots = Finset.univ.val.map xs ∧
      0 < (polynomials c i).natDegree ∧ Irreducible ((polynomials c i).map (Int.castRingHom ℚ)) := by
  intro i
  have hp := allFin_true.mp h i
  simp only [checkPacket, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hi, hii⟩, _⟩, _⟩ := hp
  obtain ⟨xs, hxs, hr, hsplit, hb⟩ := isolation_sound hi
  have hir := checkIrreducible_sound hii hsplit hb
  have hdeg : 0 < (polynomials c i).natDegree := by
    change 0 < (monicPoly c.packets[i].coeffs).natDegree
    rw [natDegree_monicPoly]
    simp only [checkIrreducible, Bool.and_eq_true, decide_eq_true_eq] at hii
    exact hii.1.1.1
  exact ⟨xs, hxs, hr, hdeg, hir⟩

/-- Acceptance proves both the strict tail count and the lower median bound
for every finite nonempty graph with the certified degree bound. -/
theorem checkCertificate_sound (c : CertData) (h : checkCertificate c = true)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ c.degree) :
    (2 * Fintype.card {v : V // eigenvalue G v < -Real.sqrt ((c.degree : ℝ) - 1)} < Fintype.card V) ∧
    -Real.sqrt ((c.degree : ℝ) - 1) ≤ (adjHermitian G).eigenvalues₀
      ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide : 1 < 2)⟩ := by
  simp only [checkCertificate, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hscalars, hpack⟩, hleft⟩, hright⟩ := h
  simp only [checkScalars, Bool.and_eq_true, decide_eq_true_eq, allFin_true] at hscalars
  obtain ⟨⟨⟨⟨⟨hsigns, hodd⟩, hobj⟩, hsplit⟩, hw⟩, hdist⟩ := hscalars
  obtain ⟨hc, he, hg, hj, hh⟩ := hsigns
  have hpos (i : Index c) : 0 < (polynomials c i).natDegree := by
    obtain ⟨_, _, _, hp, _⟩ := packet_properties c hpack i
    exact hp
  have hmon (i : Index c) : (polynomials c i).Monic := monic_monicPoly _
  have hir (i : Index c) : Irreducible ((polynomials c i).map (Int.castRingHom ℚ)) := by
    obtain ⟨_, _, _, _, hi⟩ := packet_properties c hpack i
    exact hi
  have hinj : Function.Injective (polynomials c) := by
    intro i j hij
    have heq := monicPoly_injective hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hdist i j h heq).elim
    · exact h
    · exact (hdist j i h heq.symm).elim
  have hs := split_sound hsplit.2.2
  have hsp : (c.split : ℝ) < 0 := by exact_mod_cast hsplit.2.1
  have hspl : -(c.degree : ℝ) < (c.split : ℝ) := by exact_mod_cast hsplit.1
  have hcontinuous (x : ℝ) (hx : |x| ≤ (c.degree : ℝ)) (hne : ∀ i, pEval c i x ≠ 0) :
      0 ≤ rNet c x := by
    have hx' := abs_le.mp hx
    by_cases hl : x ≤ (c.split : ℝ)
    · apply checkCover_sound c _ _ _ _ hleft _ hw (fun y _ => phi_left c hh y) x _ hne
      · exact Or.inl (by simpa only [Rat.cast_neg, Rat.cast_natCast] using hspl)
      · exact ⟨by simpa only [Rat.cast_neg, Rat.cast_natCast] using hx'.1, hl⟩
    · have hr : (c.split : ℝ) < x := lt_of_not_ge hl
      apply checkCover_sound c _ _ _ _ hright _ hw
        (fun y hy => phi_right c (hs.le.trans hy.1)) x _ hne
      · exact Or.inl (hr.trans_le (by simpa only [Rat.cast_natCast] using hx'.2))
      · exact ⟨hr.le, by simpa only [Rat.cast_natCast] using hx'.2⟩
  have hpacket (i : Index c) : 0 ≤ ((realPoly c.packets[i].coeffs).roots.map (rNet c)).sum := by
    obtain ⟨xs, hxs, hr, _, _⟩ := packet_properties c hpack i
    let p := c.packets[i]
    let skip : Index c → Bool := fun j => decide (j = i)
    let data (k : Fin p.roots.length) : LocalData := ⟨false, p.logs[k.val]?.getD []⟩
    let low (k : Fin p.roots.length) : ℚ :=
      localLower c p.roots[k] (data k) skip (rootOffset c i p.roots[k])
    have hhpack := allFin_true.mp hpack i
    simp only [checkPacket, Bool.and_eq_true, decide_eq_true_eq, allFin_true, sumFin_eq] at hhpack
    obtain ⟨⟨_, hloc⟩, hlow⟩ := hhpack
    change 0 ≤ ∑ k, low k at hlow
    have hcast : (0 : ℝ) ≤ ∑ k, (low k : ℝ) := by
      rw [← Rat.cast_sum]
      exact_mod_cast hlow
    rw [hr, Multiset.map_map]
    change 0 ≤ ∑ k, rNet c (xs k)
    refine hcast.trans (Finset.sum_le_sum fun k _ => ?_)
    have hz : pEval c i (xs k) = 0 := by
      apply (mem_roots ((hmon i).map (Int.castRingHom ℝ)).ne_zero).mp
      change xs k ∈ (realPoly c.packets[i].coeffs).roots
      rw [hr]
      exact Multiset.mem_map.mpr ⟨k, by simp, rfl⟩
    apply localLower_sound c p.roots[k] (data k) skip _ (hxs k) hw (hloc k)
    · intro j hj
      have heq : j = i := of_decide_eq_true hj
      rwa [heq]
    · intro j hj
      have hne : i ≠ j := fun eq => by simp [skip, eq] at hj
      exact pR_no_common_root (polynomials c) hmon hir hinj hne hz
    · exact rootOffset_sound c i p.roots[k] (hxs k) hz hh hs
  have hodd' : (realDual c.dual).j = 0 ∨ Odd c.degree := by
    rcases hodd with h | h
    · left
      change (c.dual.j : ℝ) = 0
      exact_mod_cast h
    · exact Or.inr (Nat.odd_iff.mpr h)
  have hobj' : (realDual c.dual).objective c.degree < 0 := by
    have hh' : (((c.dual.objective (c.degree : ℚ)) : ℚ) : ℝ) < 0 := by exact_mod_cast hobj
    simpa [Dual.objective, realDual] using hh'
  have htail := neg_tail_lt_of_cert (polynomials c) hmon hir G hdeg hpos
    (fun i => (weight c i : ℝ)) (fun i => by exact_mod_cast hw i) (realDual c.dual)
    (by change 0 ≤ (c.dual.c : ℝ); exact_mod_cast hc)
    (by change 0 ≤ (c.dual.e : ℝ); exact_mod_cast he)
    (by change 0 ≤ (c.dual.g : ℝ); exact_mod_cast hg)
    (by change 0 ≤ (c.dual.j : ℝ); exact_mod_cast hj)
    (by change 0 ≤ (c.dual.h : ℝ); exact_mod_cast hh) hodd' hobj' hcontinuous hpacket
  exact ⟨htail, lower_median_of_neg_tail_lt G _ htail⟩

end MoharGeneral.Reflective
