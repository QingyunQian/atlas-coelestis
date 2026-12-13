import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# OR-04 · Curtin–Hammett principle, pre-equilibrium form (proof)

Proofs of the statements in `CoelestisStatements/Organic/CurtinHammett.lean`, under the same
names. Catalogue id OR-04.

**Proof sketch.** Linear form: `P_B − (K k_B / k_A) P_A` has derivative
`k_B K A − (K k_B / k_A) k_A A = 0`, so it is constant, and it is `0` at `t = 0`.
Positivity: with `S = A + B = (1 + K) A`, mass balance reads `S' = −c S` with
`c = (k_A + k_B K)/(1 + K)`; then `S e^{c t}` has derivative `0`, so `S t = S 0 · e^{−c t} > 0`,
and `A = S/(1 + K) > 0`. Ratio: `P_A` has positive derivative `k_A A`, so it is strictly
increasing and `P_A t > P_A 0 = 0` for `t > 0`; divide the linear form by `P_A t`.
Free-energy form: rewrite `exp a · exp b / exp c = exp (a + b − c)` and simplify the exponent;
the prefactors `k_B T / h` cancel.
-/

namespace Coelestis.Organic

/-- Eyring rate constant `(k_B T / h) exp(−ΔG‡ / (R T))` with transmission coefficient `1`. -/
noncomputable def eyringRate (kBoltz h R T dG : ℝ) : ℝ :=
  kBoltz * T / h * Real.exp (-dG / (R * T))

/-- Conformational equilibrium constant `K = [B]/[A] = exp(−(G_B − G_A) / (R T))`. -/
noncomputable def conformerEquilibriumConstant (R T GA GB : ℝ) : ℝ :=
  Real.exp (-(GB - GA) / (R * T))

/-- **Curtin–Hammett, linear form.** Under pre-equilibrium `B = K A`, with products formed from
zero at rates `k_A A` and `k_B B`, the product amounts satisfy `P_B(t) = (K k_B / k_A) P_A(t)` at
every time. -/
theorem curtinHammett_products {A B PA PB : ℝ → ℝ} {K kA kB : ℝ} (hkA : kA ≠ 0)
    (hPre : ∀ t, B t = K * A t)
    (hPA : ∀ t, HasDerivAt PA (kA * A t) t) (hPB : ∀ t, HasDerivAt PB (kB * B t) t)
    (hPA0 : PA 0 = 0) (hPB0 : PB 0 = 0) (t : ℝ) :
    PB t = K * kB / kA * PA t := by
  have hD : ∀ x, HasDerivAt (fun s => PB s - K * kB / kA * PA s) 0 x := by
    intro x
    have h := (hPB x).sub ((hPA x).const_mul (K * kB / kA))
    convert h using 1
    rw [hPre x]
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt)
    (fun x => (hD x).deriv) t 0
  simp only [hPA0, hPB0, mul_zero, sub_zero] at hconst
  linarith

/-- Under pre-equilibrium and conformer depletion by product formation, the conformer `A` stays
present at every time, provided the initial conformer amounts are not both zero. -/
theorem curtinHammett_conformer_pos {A B : ℝ → ℝ} {K kA kB : ℝ} (hK : 0 < K)
    (hPre : ∀ t, B t = K * A t)
    (hMass : ∀ t, HasDerivAt (fun s => A s + B s) (-(kA * A t + kB * B t)) t)
    (hInit : 0 < A 0 + B 0) (t : ℝ) :
    0 < A t := by
  set c := (kA + kB * K) / (1 + K) with hc
  have h1K : 0 < 1 + K := by linarith
  have hS : ∀ x, A x + B x = (1 + K) * A x := fun x => by rw [hPre x]; ring
  have hD : ∀ x, HasDerivAt (fun s => (A s + B s) * Real.exp (c * s)) 0 x := by
    intro x
    have he : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * x) * c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).exp
    convert (hMass x).mul he using 1
    rw [hPre x, hc]
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt)
    (fun x => (hD x).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  have hpos : 0 < A t + B t := by
    by_contra hneg
    rw [not_lt] at hneg
    have : (A t + B t) * Real.exp (c * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
    linarith
  rw [hS t] at hpos
  exact pos_of_mul_pos_right hpos h1K.le

/-- **Curtin–Hammett principle.** Under pre-equilibrium, conformer depletion by product formation
and product formation from zero, the product ratio at every positive time is `K k_B / k_A`,
whatever the (not both zero) initial conformer amounts. -/
theorem curtinHammett_ratio {A B PA PB : ℝ → ℝ} {K kA kB : ℝ} (hK : 0 < K) (hkA : 0 < kA)
    (hPre : ∀ t, B t = K * A t)
    (hMass : ∀ t, HasDerivAt (fun s => A s + B s) (-(kA * A t + kB * B t)) t)
    (hInit : 0 < A 0 + B 0)
    (hPA : ∀ t, HasDerivAt PA (kA * A t) t) (hPB : ∀ t, HasDerivAt PB (kB * B t) t)
    (hPA0 : PA 0 = 0) (hPB0 : PB 0 = 0) {t : ℝ} (ht : 0 < t) :
    PB t / PA t = K * kB / kA := by
  have hApos := curtinHammett_conformer_pos hK hPre hMass hInit
  have hmono : StrictMono PA :=
    strictMono_of_hasDerivAt_pos hPA fun x => mul_pos hkA (hApos x)
  have hPApos : 0 < PA t := hPA0 ▸ hmono ht
  rw [curtinHammett_products hkA.ne' hPre hPA hPB hPA0 hPB0 t]
  field_simp

/-- **Curtin–Hammett, free-energy form.** With Eyring rate constants measured from each conformer,
`k_A` with barrier `G‡_A − G_A` and `k_B` with barrier `G‡_B − G_B`, and the Boltzmann `K`, the
product ratio `K k_B / k_A` equals `exp(−(G‡_B − G‡_A) / (R T))`: the conformer free energies
cancel. -/
theorem curtinHammett_freeEnergy (kBoltz h R T GA GB GTSA GTSB : ℝ)
    (hkBoltz : 0 < kBoltz) (hh : 0 < h) (hT : 0 < T) :
    conformerEquilibriumConstant R T GA GB * eyringRate kBoltz h R T (GTSB - GB) /
        eyringRate kBoltz h R T (GTSA - GA) =
      Real.exp (-(GTSB - GTSA) / (R * T)) := by
  unfold conformerEquilibriumConstant eyringRate
  have hpre : kBoltz * T / h ≠ 0 := by positivity
  rw [mul_div_assoc, mul_div_mul_left _ _ hpre, ← Real.exp_sub, ← Real.exp_add]
  congr 1
  ring

end Coelestis.Organic
