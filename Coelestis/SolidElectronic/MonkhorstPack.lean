import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# BS-13 · Fourier averages on Monkhorst–Pack grids

In fractional reciprocal coordinates the one-dimensional grid has points
`u_j = j/q + (1-q)/(2q)`, for `0 ≤ j < q`. This is the zero-based form of
Monkhorst and Pack's Eq. (3) (Phys. Rev. B 13, 5188, 1976). For integer
lattice coordinate `m`, the equal-weight mean of `exp(2π i m u_j)` is zero
unless `q ∣ m`. In the divisible case it is the phase from the grid shift,
which can be −1 for even q.

The finite product grid has a positive point count in each direction.
Pairing real-space lattice coordinates with fractional reciprocal coordinates
uses an integer vector `m`, so the plane wave factors into coordinate modes.
The mean vanishes if any coordinate fails divisibility. In particular, on the
box `|m_i| < q_i` the rule returns the zero-mode indicator, the normalized
Brillouin-zone average of an individual Fourier character. The proof factors
the product grid sum and uses the geometric sum in each direction. This
covers the full equal-weight grid; symmetry reduction and convergence for
general integrands are outside the statement.
-/

namespace Coelestis.SolidElectronic

open scoped BigOperators

/-- Offset from the zero-based unshifted grid, in fractional reciprocal coordinates. -/
noncomputable def monkhorstPackShift (q : ℕ) : ℝ :=
  (1 - (q : ℝ)) / (2 * q)

/-- Fractional reciprocal coordinate of grid point `j` in one direction. -/
noncomputable def monkhorstPackCoordinate (q : ℕ) (j : Fin q) : ℝ :=
  (j.val : ℝ) / q + monkhorstPackShift q

/-- The Fourier character associated with an integer real-space lattice coordinate. -/
noncomputable def latticeFourierMode (m : ℤ) (u : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (u : ℂ))

private theorem monkhorstPack_ratio_eq_one_iff (q : ℕ) (hq : 0 < q) (m : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q : ℂ)) = 1 ↔ (q : ℤ) ∣ m := by
  rw [Complex.exp_eq_one_iff]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · rintro ⟨k, hk⟩
    have h := (div_eq_iff hqC).mp hk
    have hc : (m : ℂ) = (q : ℂ) * (k : ℂ) := by
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      linear_combination h
    exact ⟨k, by exact_mod_cast hc⟩
  · rintro ⟨k, rfl⟩
    use k
    push_cast
    apply (div_eq_iff hqC).mpr
    ring

/-- In one direction, only multiples of the grid size survive, with the phase of the shift. -/
theorem monkhorstPack_average_1d (q : ℕ) (hq : 0 < q) (m : ℤ) :
    (∑ j : Fin q, latticeFourierMode m (monkhorstPackCoordinate q j)) / (q : ℂ) =
      if (q : ℤ) ∣ m then latticeFourierMode m (monkhorstPackShift q) else 0 := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let a : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (q : ℂ)
  let phase : ℂ := latticeFourierMode m (monkhorstPackShift q)
  have hsum :
      (∑ j : Fin q, latticeFourierMode m (monkhorstPackCoordinate q j)) =
        phase * ∑ j ∈ Finset.range q, Complex.exp a ^ j := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_natCast_mul]
    change latticeFourierMode m (monkhorstPackCoordinate q j) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        (monkhorstPackShift q : ℂ)) * Complex.exp ((j.val : ℂ) * a)
    rw [← Complex.exp_add]
    unfold latticeFourierMode monkhorstPackCoordinate a
    push_cast
    congr 1
    ring
  rw [hsum]
  change _ = if (q : ℤ) ∣ m then phase else 0
  have hratio := monkhorstPack_ratio_eq_one_iff q hq m
  change Complex.exp a = 1 ↔ (q : ℤ) ∣ m at hratio
  by_cases hdvd : (q : ℤ) ∣ m
  · simp [hdvd, hratio.mpr hdvd, hqC]
  · have hpow : Complex.exp a ^ q = 1 := by
      rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
      use m
      unfold a
      field_simp
    have hgeom := geom_sum_mul (Complex.exp a) q
    rw [hpow, sub_self] at hgeom
    have hzero := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (mt hratio.mp hdvd))
    simp [hdvd, hzero]

/-- The normalized Fourier average on the full product grid, with points per axis given by q. -/
noncomputable def monkhorstPackAverage (d : ℕ) (q : Fin d → ℕ) (m : Fin d → ℤ) : ℂ :=
  (∑ j : (i : Fin d) → Fin (q i), ∏ i, latticeFourierMode (m i)
    (monkhorstPackCoordinate (q i) (j i))) / (∏ i, (q i : ℂ))

/-- A product-grid Fourier average vanishes unless every lattice coordinate is divisible by the
corresponding grid size. The surviving phase is the product of the coordinate phases. -/
theorem monkhorstPack_average (d : ℕ) (q : Fin d → ℕ) (hq : ∀ i, 0 < q i) (m : Fin d → ℤ) :
    monkhorstPackAverage d q m =
      if ∀ i, (q i : ℤ) ∣ m i then
        ∏ i, latticeFourierMode (m i) (monkhorstPackShift (q i))
      else 0 := by
  classical
  let f (i : Fin d) (j : Fin (q i)) :=
    latticeFourierMode (m i) (monkhorstPackCoordinate (q i) j)
  have hfactor : (∑ j : (i : Fin d) → Fin (q i), ∏ i, f i (j i)) =
      ∏ i, ∑ j, f i j := by
    simpa only [Fintype.piFinset_univ] using (Finset.prod_univ_sum (fun _ ↦ Finset.univ) f).symm
  unfold monkhorstPackAverage
  rw [hfactor, ← Finset.prod_div_distrib]
  unfold f
  simp_rw [monkhorstPack_average_1d _ (hq _)]
  by_cases hdvd : ∀ i, (q i : ℤ) ∣ m i
  · simp [hdvd]
  · obtain ⟨i, hi⟩ := not_forall.mp hdvd
    rw [ite_eq_right hdvd]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The grid reproduces the zero-mode indicator on the box of low Fourier modes. -/
theorem monkhorstPack_average_low (d : ℕ) (q : Fin d → ℕ) (hq : ∀ i, 0 < q i)
    (m : Fin d → ℤ) (hlow : ∀ i, (m i).natAbs < q i) :
    monkhorstPackAverage d q m = if m = 0 then 1 else 0 := by
  classical
  rw [monkhorstPack_average d q hq m]
  by_cases hm : m = 0
  · subst m
    simp [latticeFourierMode]
  · rw [ite_eq_right hm, ite_eq_right]
    intro hdvd
    apply hm
    funext i
    change m i = 0
    by_contra hi
    have hdiv : q i ∣ (m i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr (hdvd i)
    exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) hdiv)) (hlow i)

end Coelestis.SolidElectronic
