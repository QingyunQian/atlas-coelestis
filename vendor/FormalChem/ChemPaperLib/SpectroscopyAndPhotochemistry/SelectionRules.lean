import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inversion selection rules and Morse vibrational levels

## ModelAssumptions

A group with a central involution acts linearly on a vector space. The scalar
field has characteristic different from two. The matrix element uses a
group-invariant bilinear form, which may be degenerate or nonsymmetric.
The IR operator anticommutes with inversion and the Raman operator commutes
with it. The selection rules concern initial and final inversion eigenstates.
For example, on the real plane, inversion by the matrix diag(1, −1) sends
(1, 1) to (1, −1), which differs from both (1, 1) and −(1, 1). Such a state
has both parity components and the eigenstate selection rules do not apply.

The Morse model uses a positive harmonic frequency and positive anharmonicity.
For anharmonicity below one the ground state is bound. The bound vibrational
indices are natural numbers strictly below the vertex of the energy parabola.
The Birge–Sponer sum measures energy relative to the ground state.
-/

noncomputable section

namespace ChemPaperLib.SpectroscopyAndPhotochemistry.SelectionRules

/-- The distinguished central element representing inversion. -/
structure CentralInvolution (G : Type*) [Group G] where
  inv : G
  sq : inv * inv = 1
  central : ∀ g, inv * g = g * inv

section Parity

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
variable (I : CentralInvolution G) (ρ : G →* Module.End K V)

def IsEvenState (v : V) : Prop := ρ I.inv v = v

def IsOddState (v : V) : Prop := ρ I.inv v = -v

def geradeSubmodule : Submodule K V := LinearMap.ker (ρ I.inv - 1)

def ungeradeSubmodule : Submodule K V := LinearMap.ker (ρ I.inv + 1)

def projG : Module.End K V := (1 / 2 : K) • (1 + ρ I.inv)

def projU : Module.End K V := (1 / 2 : K) • (1 - ρ I.inv)

def IsInvariantBilin (B : V →ₗ[K] V →ₗ[K] K) : Prop :=
  ∀ g u v, B (ρ g u) (ρ g v) = B u v

def IsEvenOp (T : Module.End K V) : Prop := ∀ v, ρ I.inv (T v) = T (ρ I.inv v)

def IsOddOp (T : Module.End K V) : Prop := ∀ v, ρ I.inv (T v) = -T (ρ I.inv v)

theorem projG_apply (v : V) : projG I ρ v = (1 / 2 : K) • (v + ρ I.inv v) := rfl

theorem projU_apply (v : V) : projU I ρ v = (1 / 2 : K) • (v - ρ I.inv v) := rfl

private theorem invert_twice (v : V) : ρ I.inv (ρ I.inv v) = v := by
  change (ρ I.inv * ρ I.inv) v = v
  rw [← map_mul, I.sq, map_one]
  rfl

private theorem projG_even (v : V) : IsEvenState I ρ (projG I ρ v) := by
  unfold IsEvenState
  rw [projG_apply, map_smul, map_add, invert_twice, add_comm]

private theorem projU_odd (v : V) : IsOddState I ρ (projU I ρ v) := by
  unfold IsOddState
  rw [projU_apply, map_smul, map_sub, invert_twice, ← smul_neg, neg_sub]

variable [NeZero (2 : K)]

private theorem half_double (v : V) : (1 / 2 : K) • (v + v) = v := by
  rw [← two_smul K v, smul_smul, one_div, inv_mul_cancel₀ (NeZero.ne _), one_smul]

theorem projG_add_projU : projG I ρ + projU I ρ = 1 := by
  apply LinearMap.ext
  intro v
  change projG I ρ v + projU I ρ v = v
  rw [projG_apply, projU_apply, ← smul_add, add_add_sub_cancel, half_double]

private theorem components_of_sum {g u : V} (hg : IsEvenState I ρ g) (hu : IsOddState I ρ u) :
    projG I ρ (g + u) = g ∧ projU I ρ (g + u) = u := by
  change ρ I.inv g = g at hg
  change ρ I.inv u = -u at hu
  rw [projG_apply, projU_apply, map_add, hg, hu]
  constructor
  · convert half_double (K := K) g using 2
    abel
  · convert half_double (K := K) u using 2
    abel

theorem decomp_gerade_ungerade (v : V) :
    ∃! p : V × V, IsEvenState I ρ p.1 ∧ IsOddState I ρ p.2 ∧ v = p.1 + p.2 := by
  refine ⟨(projG I ρ v, projU I ρ v), ⟨projG_even I ρ v, projU_odd I ρ v, ?_⟩, ?_⟩
  · exact (LinearMap.congr_fun (projG_add_projU I ρ) v).symm
  · rintro ⟨g, u⟩ ⟨hg, hu, rfl⟩
    obtain ⟨h₁, h₂⟩ := components_of_sum I ρ hg hu
    exact Prod.ext h₁.symm h₂.symm

theorem isEvenState_iff_snd_eq_zero {v g u : V} (hg : IsEvenState I ρ g)
    (hu : IsOddState I ρ u) (hs : v = g + u) : IsEvenState I ρ v ↔ u = 0 := by
  constructor
  · intro hv
    have h := (components_of_sum I ρ hg hu).2
    rw [← hs, projU_apply, show ρ I.inv v = v from hv, sub_self, smul_zero] at h
    exact h.symm
  · rintro rfl
    simpa [hs] using hg

theorem isOddState_iff_fst_eq_zero {v g u : V} (hg : IsEvenState I ρ g)
    (hu : IsOddState I ρ u) (hs : v = g + u) : IsOddState I ρ v ↔ g = 0 := by
  constructor
  · intro hv
    have h := (components_of_sum I ρ hg hu).1
    rw [← hs, projG_apply, show ρ I.inv v = -v from hv, add_neg_cancel, smul_zero] at h
    exact h.symm
  · rintro rfl
    simpa [hs] using hu

theorem not_even_and_odd {v : V} (hv : v ≠ 0) : ¬ (IsEvenState I ρ v ∧ IsOddState I ρ v) := by
  rintro ⟨he, ho⟩
  exact hv ((isOddState_iff_fst_eq_zero I ρ he (show IsOddState I ρ 0 by simp [IsOddState])
    (add_zero v).symm).mp ho)

theorem projG_idempotent : projG I ρ * projG I ρ = projG I ρ := by
  apply LinearMap.ext
  intro v
  change projG I ρ (projG I ρ v) = _
  rw [projG_apply I ρ (projG I ρ v), show ρ I.inv (projG I ρ v) = _ from projG_even I ρ v,
    half_double]

theorem projU_idempotent : projU I ρ * projU I ρ = projU I ρ := by
  apply LinearMap.ext
  intro v
  change projU I ρ (projU I ρ v) = _
  rw [projU_apply I ρ (projU I ρ v), show ρ I.inv (projU I ρ v) = _ from projU_odd I ρ v,
    sub_neg_eq_add, half_double]

variable {B : V →ₗ[K] V →ₗ[K] K} {u v : V} {T : Module.End K V}

private theorem zero_of_neg_eq {a : K} (ha : -a = a) : a = 0 := by
  have h : 2 * a = 0 := by
    calc
      2 * a = a + a := two_mul a
      _ = -a + a := congrArg (· + a) ha.symm
      _ = 0 := neg_add_cancel a
  exact (mul_eq_zero.mp h).resolve_left (NeZero.ne _)

theorem invariantBilin_even_odd_eq_zero (hB : IsInvariantBilin ρ B)
    (hu : IsEvenState I ρ u) (hv : IsOddState I ρ v) : B u v = 0 := by
  apply zero_of_neg_eq
  simpa only [show ρ I.inv u = u from hu, show ρ I.inv v = -v from hv, map_neg]
    using hB I.inv u v

theorem invariantBilin_odd_even_eq_zero (hB : IsInvariantBilin ρ B)
    (hu : IsOddState I ρ u) (hv : IsEvenState I ρ v) : B u v = 0 := by
  apply zero_of_neg_eq
  simpa only [show ρ I.inv u = -u from hu, show ρ I.inv v = v from hv, map_neg,
    LinearMap.neg_apply] using hB I.inv u v

omit [NeZero (2 : K)] in
theorem evenOp_maps_even (hT : IsEvenOp I ρ T) (hv : IsEvenState I ρ v) :
    IsEvenState I ρ (T v) := (hT v).trans (congrArg T hv)

omit [NeZero (2 : K)] in
theorem evenOp_maps_odd (hT : IsEvenOp I ρ T) (hv : IsOddState I ρ v) :
    IsOddState I ρ (T v) := by
  unfold IsOddState at *
  rw [hT, hv, map_neg]

omit [NeZero (2 : K)] in
theorem oddOp_flips_parity (hT : IsOddOp I ρ T) (v : V) :
    (IsEvenState I ρ v → IsOddState I ρ (T v)) ∧
    (IsOddState I ρ v → IsEvenState I ρ (T v)) := by
  unfold IsOddState IsEvenState
  rw [hT]
  constructor <;> intro h <;> simp [h]

theorem evenOp_couples_same_parity (hB : IsInvariantBilin ρ B) (hT : IsEvenOp I ρ T)
    (hu : IsEvenState I ρ u ∨ IsOddState I ρ u) (hv : IsEvenState I ρ v ∨ IsOddState I ρ v)
    (h : B u (T v) ≠ 0) : IsEvenState I ρ u ↔ IsEvenState I ρ v := by
  constructor
  · exact fun he => hv.resolve_right fun ho =>
      h (invariantBilin_even_odd_eq_zero I ρ hB he (evenOp_maps_odd I ρ hT ho))
  · exact fun he => hu.resolve_right fun ho =>
      h (invariantBilin_odd_even_eq_zero I ρ hB ho (evenOp_maps_even I ρ hT he))

theorem oddOp_couples_opposite_parity (hB : IsInvariantBilin ρ B) (hT : IsOddOp I ρ T)
    (hu : IsEvenState I ρ u ∨ IsOddState I ρ u) (hv : IsEvenState I ρ v ∨ IsOddState I ρ v)
    (h : B u (T v) ≠ 0) : IsEvenState I ρ u ↔ IsOddState I ρ v := by
  obtain ⟨flipEven, flipOdd⟩ := oddOp_flips_parity I ρ hT v
  constructor
  · exact fun he => hv.resolve_left fun he' =>
      h (invariantBilin_even_odd_eq_zero I ρ hB he (flipEven he'))
  · exact fun ho => hu.resolve_right fun ho' =>
      h (invariantBilin_odd_even_eq_zero I ρ hB ho' (flipOdd ho))

theorem mutualExclusion {ir raman : Module.End K V} (hB : IsInvariantBilin ρ B)
    (hir : IsOddOp I ρ ir) (hr : IsEvenOp I ρ raman)
    (hu : IsEvenState I ρ u ∨ IsOddState I ρ u) (hv : IsEvenState I ρ v ∨ IsOddState I ρ v) :
    (B u (ir v) ≠ 0 → B u (raman v) = 0) ∧ (B u (raman v) ≠ 0 → B u (ir v) = 0) := by
  suffices excl : B u (ir v) ≠ 0 → B u (raman v) ≠ 0 → False from
    ⟨fun hi => by_contra (excl hi), fun hr' => by_contra fun hi => excl hi hr'⟩
  intro hi hr'
  have hn : v ≠ 0 := by rintro rfl; simp at hi
  have eqv := (evenOp_couples_same_parity I ρ hB hr hu hv hr').symm.trans
    (oddOp_couples_opposite_parity I ρ hB hir hu hv hi)
  exact not_even_and_odd I ρ hn (hv.elim (fun he => ⟨he, eqv.mp he⟩) (fun ho => ⟨eqv.mpr ho, ho⟩))

end Parity

section Plane

/-- The generator of the two-element inversion group. -/
def planeInversion : CentralInvolution (Multiplicative (ZMod 2)) where
  inv := Multiplicative.ofAdd 1
  sq := by decide
  central := mul_comm _

private theorem plane_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = planeInversion.inv := by
  revert g
  change ∀ g : Fin 2, g = 0 ∨ g = 1
  exact Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩

private def reflection : Module.End ℝ (ℝ × ℝ) :=
  LinearMap.prodMap (1 : Module.End ℝ ℝ) (-1 : Module.End ℝ ℝ)

/-- The nontrivial group element reflects the second coordinate. -/
def planeRep : Multiplicative (ZMod 2) →* Module.End ℝ (ℝ × ℝ) where
  toFun g := if g = 1 then 1 else reflection
  map_one' := by simp
  map_mul' g h := by
    have hs : planeInversion.inv ≠ 1 := by decide
    rcases plane_cases g with rfl | rfl <;> rcases plane_cases h with rfl | rfl <;>
      simp [planeInversion.sq, hs]
    apply LinearMap.ext
    intro v
    change v = (v.1, - -v.2)
    simp

def planeDot : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  let x := LinearMap.fst ℝ ℝ ℝ
  let y := LinearMap.snd ℝ ℝ ℝ
  LinearMap.BilinForm.linMulLin x x + LinearMap.BilinForm.linMulLin y y

def planeSwap : Module.End ℝ (ℝ × ℝ) := (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap

/-- The plane realizes both operator parities, an invariant pairing and nonzero eigenstates. -/
theorem mutualExclusion_example :
    IsInvariantBilin planeRep planeDot ∧
    IsEvenOp planeInversion planeRep LinearMap.id ∧ IsOddOp planeInversion planeRep planeSwap ∧
    IsEvenState planeInversion planeRep (1, 0) ∧ IsOddState planeInversion planeRep (0, 1) := by
  refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro g u v
    rcases plane_cases g with rfl | rfl
    · simp
    · change u.1 * v.1 + (-u.2) * (-v.2) = u.1 * v.1 + u.2 * v.2
      simp
  · intro v
    change (v.2, -v.1) = (- -v.2, -v.1)
    simp
  · change ((1, -(0 : ℝ)) : ℝ × ℝ) = (1, 0)
    simp
  · change ((0, -(1 : ℝ)) : ℝ × ℝ) = (-0, -1)
    simp

/-- Each basis transition has one unit matrix element and one vanishing element. -/
theorem example_transition_nonvanishing :
    planeDot (1, 0) (LinearMap.id (R := ℝ) (1, 0)) = 1 ∧
    planeDot (1, 0) (planeSwap (1, 0)) = 0 ∧
    planeDot (0, 1) (LinearMap.id (R := ℝ) (1, 0)) = 0 ∧
    planeDot (0, 1) (planeSwap (1, 0)) = 1 := by
  norm_num [planeDot, LinearMap.BilinForm.linMulLin_apply, planeSwap]

end Plane

section Morse

def morseEnergy (ωe xe v : ℝ) : ℝ := ωe * (v + 1/2) - ωe * xe * (v + 1/2)^2

def morseSpacing (ωe xe v : ℝ) : ℝ := morseEnergy ωe xe (v + 1) - morseEnergy ωe xe v

def morseDissocBound (ωe xe : ℝ) : ℝ := ωe * (1 - xe)^2 / (4 * xe)

def IsBoundLevel (xe : ℝ) (v : ℕ) : Prop := (v : ℝ) + 1/2 < 1 / (2 * xe)

def morseVMax (xe : ℝ) : ℕ := ⌈1 / (2 * xe) - 1/2⌉₊ - 1

theorem morseSpacing_eq (ωe xe v : ℝ) : morseSpacing ωe xe v = ωe * (1 - 2 * xe * (v + 1)) := by
  unfold morseSpacing morseEnergy
  ring

theorem morseSpacing_strictAnti {ωe xe : ℝ} (hω : 0 < ωe) (hx : 0 < xe) :
    StrictAntiOn (morseSpacing ωe xe) (Set.Ici 0) := by
  intro v _ w _ hvw
  rw [morseSpacing_eq, morseSpacing_eq]
  apply mul_lt_mul_of_pos_left _ hω
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (by linarith) (by positivity)) _

theorem morseSpacing_pos_iff {ωe xe v : ℝ} (hω : 0 < ωe) (hx : 0 < xe) :
    0 < morseSpacing ωe xe v ↔ v + 1 < 1 / (2 * xe) := by
  rw [morseSpacing_eq, mul_pos_iff_of_pos_left hω, sub_pos, lt_div_iff₀ (by positivity), mul_comm]

theorem isBoundLevel_zero_iff {xe : ℝ} (hx : 0 < xe) : IsBoundLevel xe 0 ↔ xe < 1 := by
  unfold IsBoundLevel
  rw [lt_div_iff₀ (by positivity)]
  norm_num
  ring_nf

private theorem vertex_eq {xe : ℝ} (hx : 0 < xe) :
    1 / (2 * xe) - 1/2 = (1 - xe) / (2 * xe) := by
  field_simp

theorem isBoundLevel_iff_vertex {xe : ℝ} (hx : 0 < xe) (v : ℕ) :
    IsBoundLevel xe v ↔ (v : ℝ) < (1 - xe) / (2 * xe) := by
  rw [← vertex_eq hx, lt_sub_iff_add_lt]
  rfl

theorem morseVMax_lt {xe : ℝ} (hx : 0 < xe) (hx₁ : xe < 1) :
    (morseVMax xe : ℝ) < (1 - xe) / (2 * xe) ∧ IsBoundLevel xe (morseVMax xe) ∧
    ¬ IsBoundLevel xe (morseVMax xe + 1) := by
  let vertex := (1 - xe) / (2 * xe)
  have hp : 0 < ⌈vertex⌉₊ := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hx₁) (by positivity))
  have hnext : morseVMax xe + 1 = ⌈vertex⌉₊ := by
    unfold morseVMax
    rw [vertex_eq hx]
    exact Nat.sub_add_cancel hp
  have hlt : (morseVMax xe : ℝ) < vertex := Nat.lt_ceil.mp (by omega)
  refine ⟨hlt, (isBoundLevel_iff_vertex hx _).mpr hlt, ?_⟩
  rw [isBoundLevel_iff_vertex hx, hnext]
  exact not_lt_of_ge (Nat.le_ceil vertex)

theorem birgeSponer_telescope (ωe xe : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, morseSpacing ωe xe k = morseEnergy ωe xe n - morseEnergy ωe xe 0 := by
  simpa [morseSpacing] using Finset.sum_range_sub (fun k : ℕ => morseEnergy ωe xe k) n

private theorem dissoc_remainder (ωe : ℝ) {xe : ℝ} (hx : 0 < xe) (v : ℝ) :
    morseDissocBound ωe xe - (morseEnergy ωe xe v - morseEnergy ωe xe 0) =
      (ωe / (4 * xe)) * ((1 - xe) - 2 * xe * v)^2 := by
  unfold morseDissocBound morseEnergy
  field_simp
  ring

theorem morseEnergy_sub_le_dissoc {ωe xe : ℝ} (hω : 0 < ωe) (hx : 0 < xe) (v : ℝ) :
    morseEnergy ωe xe v - morseEnergy ωe xe 0 ≤ morseDissocBound ωe xe := by
  rw [← sub_nonneg, dissoc_remainder ωe hx]
  positivity

theorem morseEnergy_sub_eq_iff {ωe xe : ℝ} (hω : 0 < ωe) (hx : 0 < xe) (v : ℝ) :
    morseEnergy ωe xe v - morseEnergy ωe xe 0 = morseDissocBound ωe xe ↔
      v = (1 - xe) / (2 * xe) := by
  have hf : ωe / (4 * xe) ≠ 0 := ne_of_gt (by positivity)
  rw [eq_comm, ← sub_eq_zero, dissoc_remainder ωe hx, mul_eq_zero, or_iff_right hf,
    sq_eq_zero_iff, sub_eq_zero, eq_div_iff (by positivity)]
  rw [mul_comm v, eq_comm]

/-- The vertex is attainable on the nonnegative real domain exactly up to unit anharmonicity. -/
theorem morseDissocBound_attained_iff {ωe xe : ℝ} (hω : 0 < ωe) (hx : 0 < xe) :
    (∃ v : ℝ, 0 ≤ v ∧ morseEnergy ωe xe v - morseEnergy ωe xe 0 = morseDissocBound ωe xe) ↔
      xe ≤ 1 := by
  have hden : 0 < 2 * xe := by positivity
  constructor
  · rintro ⟨v, hv, he⟩
    rw [(morseEnergy_sub_eq_iff hω hx v).mp he] at hv
    have h := (le_div_iff₀ hden).mp hv
    linarith
  · intro hx₁
    exact ⟨_, div_nonneg (sub_nonneg.mpr hx₁) hden.le, (morseEnergy_sub_eq_iff hω hx _).mpr rfl⟩

theorem morse_bound_sum_lt_dissoc {ωe xe : ℝ} (hω : 0 < ωe) (hx : 0 < xe) (hx₁ : xe < 1) :
    (∑ k ∈ Finset.range (morseVMax xe), morseSpacing ωe xe k =
      morseEnergy ωe xe (morseVMax xe) - morseEnergy ωe xe 0) ∧
    morseDissocBound ωe xe - (morseEnergy ωe xe (morseVMax xe) - morseEnergy ωe xe 0) =
      (ωe / (4 * xe)) * ((1 - xe) - 2 * xe * (morseVMax xe : ℝ))^2 ∧
    0 < morseDissocBound ωe xe - (morseEnergy ωe xe (morseVMax xe) - morseEnergy ωe xe 0) := by
  refine ⟨birgeSponer_telescope ωe xe _, dissoc_remainder ωe hx _, ?_⟩
  have hv := (lt_div_iff₀ (by positivity)).mp (morseVMax_lt hx hx₁).1
  have hgap : 0 < (1 - xe) - 2 * xe * (morseVMax xe : ℝ) := by linarith
  rw [dissoc_remainder ωe hx]
  positivity

end Morse

end ChemPaperLib.SpectroscopyAndPhotochemistry.SelectionRules
