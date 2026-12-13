import Conjectures.PerdewSunFx.Core.Cover
import Conjectures.PerdewSunFx.Core.BoxWindows

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Certificate
open MeasureTheory Set
noncomputable section

def coord (i : ℕ) : ℝ := i / grid

theorem coord_mono {a b : ℕ} (h : a ≤ b) : coord a ≤ coord b := by
  unfold coord
  gcongr

theorem coord_add (i h : ℕ) : coord (i+h) = coord i + coord h := by simp [coord,add_div]

def coverF (i h : ℕ) : CoverAxis → ℝ → ℝ
  | .leaf v, x => x^6 * (Ico (coord i) (coord (i+h))).indicator (fun _ => (v.p:ℝ)/precision) x
  | .node _ l r, x => coverF i (h/2) l x + coverF (i+h/2) (h/2) r x

theorem coverF_meas (i h : ℕ) (t : CoverAxis) : Measurable (coverF i h t) := by
  induction t generalizing i h with
  | leaf v =>
    exact (measurable_id.pow_const (6 : ℕ)).mul
      ((measurable_const (a := (v.p : ℝ) / precision)).indicator
        (measurableSet_Ico (a := coord i) (b := coord (i+h))))
  | node v l r il ir => exact (il ..).add (ir ..)

theorem coverF_nonneg (i h : ℕ) (t : CoverAxis) (x : ℝ) : 0 ≤ coverF i h t x := by
  induction t generalizing i h with
  | leaf v =>
    simp only [coverF]
    apply mul_nonneg (by positivity)
    exact indicator_nonneg (fun _ _ => by positivity) _
  | node v l r il ir => exact add_nonneg (il ..) (ir ..)

theorem coverF_moment (i h : ℕ) (t : CoverAxis) :
    Integrable (fun z : Point3 => coverF i h t ‖z‖ / ‖z‖^7) ∧
    (∫ z : Point3, coverF i h t ‖z‖ / ‖z‖^7) =
      4 * Real.pi * ((coverMoment i h t : ℝ)/(2*grid^2*precision)) := by
  induction t generalizing i h with
  | leaf v =>
    let s : Finset Unit := {()}
    let a := fun _ : Unit => coord i
    let b := fun _ : Unit => coord (i+h)
    let p := fun _ : Unit => (v.p:ℝ)/precision
    have hI := radial_integrable_piecewise_p s a b p
    have hv := radial_integral_piecewise_p s a b p
      (fun _ _ => by dsimp [a,coord]; positivity) (fun _ _ => coord_mono (Nat.le_add_right _ _))
    simp [s,a,b,p] at hI hv
    refine ⟨hI,hv.trans ?_⟩
    simp only [coverMoment,coord,Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_add_right i h) 2),Nat.cast_pow,Nat.cast_add]
    ring
  | node v l r il ir =>
    obtain ⟨hl,vl⟩ := il i (h/2)
    obtain ⟨hr,vr⟩ := ir (i+h/2) (h/2)
    simp only [coverF, add_div, coverMoment, Nat.cast_add]
    exact ⟨hl.add hr,by rw [integral_add hl hr, vl, vr]; ring⟩

end
end PerdewSunFx.Certificate
