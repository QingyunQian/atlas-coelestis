import Conjectures.PerdewSunFx.Core.Certificate
import Conjectures.PerdewSunFx.Core.ScaleLocalizedBochner
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx
namespace Certificate
open MeasureTheory Set
open scoped ENNReal

noncomputable section

def bins := PerdewSunReflect.ks.zip PerdewSunReflect.ks.tail
abbrev Bin := Fin bins.length

def leftIndex (i : Bin) := bins[i].1.1
def rightIndex (i : Bin) := bins[i].2.1
def leftHeight (i : Bin) := bins[i].1.2
def rightHeight (i : Bin) := bins[i].2.2

private theorem indices_lt : ∀ i : Bin, leftIndex i < rightIndex i := by
  set_option maxRecDepth 100000 in decide +kernel

def cellMoment (i : Bin) : ℕ :=
  (rightIndex i - leftIndex i) *
    ((2*leftIndex i + rightIndex i)*leftHeight i +
      (leftIndex i + 2*rightIndex i)*rightHeight i)

private theorem moment_sum : ∑ i : Bin, cellMoment i = PerdewSunReflect.momentNum PerdewSunReflect.ks := by
  set_option maxRecDepth 100000 in decide +kernel


def left (i : Bin) : ℝ := leftIndex i / 32768
def right (i : Bin) : ℝ := rightIndex i / 32768
def heightL (i : Bin) : ℝ := leftHeight i / 100000
def heightR (i : Bin) : ℝ := rightHeight i / 100000

def radial (x : ℝ) : ℝ := x^6 * ∑ i : Bin,
  (Ico (left i) (right i)).indicator (binAffine (left i) (right i) (heightL i) (heightR i)) x

theorem radial_measurable : Measurable radial := by
  have hm (i : Bin) : Measurable (binAffine (left i) (right i) (heightL i) (heightR i)) := by
    unfold binAffine
    fun_prop
  let g (i : Bin) := (Ico (left i) (right i)).indicator (binAffine (left i) (right i) (heightL i) (heightR i))
  have hg (i : Bin) : Measurable (g i) := (hm i).indicator measurableSet_Ico
  have hsum := Finset.measurable_fun_sum (f := g) Finset.univ (fun i _ => hg i)
  exact (measurable_id.pow_const (6 : ℕ)).mul hsum

theorem radial_nonneg (x : ℝ) : 0 ≤ radial x := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  by_cases hx : x ∈ Ico (left i) (right i)
  · rw [indicator_of_mem hx]
    unfold binAffine
    have hp : 0 ≤ heightL i := by unfold heightL; positivity
    have hq : 0 ≤ heightR i := by unfold heightR; positivity
    exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) hp)
      (mul_nonneg (sub_nonneg.mpr hx.1) hq)) (sub_nonneg.mpr (hx.1.trans hx.2.le))
  · simp [hx]

theorem radial_moment :
    Integrable (fun z : Point3 => radial ‖z‖ / ‖z‖^7) ∧
    (∫ z : Point3, radial ‖z‖ / ‖z‖^7) = 4 * Real.pi * (4207449771231 / 214748364800000) := by
  have h := radial_integral_piecewise_affine Finset.univ left right heightL heightR
    (fun i _ => by unfold left; positivity)
    (fun i _ => by unfold left right; gcongr; exact_mod_cast indices_lt i)
  refine ⟨h.1,h.2.trans (congrArg (4 * Real.pi * ·) ?_)⟩
  have term (i : Bin) :
      (right i - left i) * ((2 * left i + right i) * heightL i +
      (left i + 2 * right i) * heightR i) / 6 =
      (cellMoment i : ℝ) / (6 * 32768^2 * 100000) := by
    unfold right left heightL heightR cellMoment
    push_cast [Nat.cast_sub (indices_lt i).le]
    ring
  simp_rw [term, ← Finset.sum_div, ← Nat.cast_sum, moment_sum]
  have m := PerdewSunReflect.checkedCertificate.2.2.2.2.2.2.2.2.1
  have e := congrArg (Rat.cast (K := ℝ)) (eq_of_beq m)
  change ((PerdewSunReflect.q _ _ : ℚ) : ℝ) = ((PerdewSunReflect.q _ _ : ℚ) : ℝ) at e
  generalize PerdewSunReflect.momentNum PerdewSunReflect.ks = n at e ⊢
  norm_num [PerdewSunReflect.q, PerdewSunReflect.cfg,Rat.cast_divInt] at e ⊢
  linarith only [e]

/-- Coefficients of the three normalized box windows. -/
def windows : Fin 3 → ℝ := ![1/2, 1/2, 1/3]
def frequencies : Fin 3 → ℝ := ![39/4, 16, 33/4]
def weights : Fin 3 → ℝ := ![429/100, 136/25, 1287/400]

def correction (a b : ℝ) : ℝ :=
  ∑ i : Fin 3, weights i * windowDelta (windows i) (frequencies i) a b

def Envelope : Prop := ∀ a b : ℝ, 0 < b → b ≤ a →
  a^3*b^3*(1-a-b+correction a b) ≤ radial a + radial b

/-- A rational scale sufficiently close to the minimizer preserves all three output roundings. -/
def scale : ℝ := 78966516 / 100000000
def commonBound : ℝ := 1184497745 / 1000000000

theorem exchange_of_envelope (henv : Envelope) {N : ℕ} (φ : SlaterOrbitals N) :
    negExchangeEnergy φ ≤ ENNReal.ofReal commonBound * densityFourThirds (density φ) := by
  have h := scaleLocalized_exchange_bound_of_envelope Finset.univ windows frequencies weights
    (fun i _ => by fin_cases i <;> norm_num [windows])
    (fun i _ => by fin_cases i <;> norm_num [frequencies])
    (fun i _ => by fin_cases i <;> norm_num [weights]) radial radial_measurable radial_nonneg
    radial_moment.1 henv φ (lam := scale) (by norm_num [scale])
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [radial_moment.2]
  unfold scale commonBound
  calc
    _ ≤ 78966516 / 100000000 + 4 * (3.141592654 : ℝ) * (4207449771231 / 214748364800000) / (78966516 / 100000000)^2 := by
      gcongr
      linarith only [Real.pi_lt_d20]
    _ ≤ _ := by norm_num

end
end Certificate
end PerdewSunFx
