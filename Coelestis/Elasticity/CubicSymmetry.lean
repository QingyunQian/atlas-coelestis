import OMAIElasticity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt

/-!
# EA-02 · Cubic and isotropic stiffness

Elastic stiffness is a fourth-rank Cartesian tensor with both minor symmetries supplied as
hypotheses. The cube axes are coordinate axes. A signed permutation acts on each of the
four tensor indices. Reflections can be included because multiplying a transformation by
`-I` does not change its action on this even-rank tensor.

The three constants are `C₀₀₀₀`, `C₀₀₁₁`, and `C₁₂₁₂`. In engineering Voigt notation
`(xx, yy, zz, yz, xz, xy)`, stiffness pairs ordinary shear stress with doubled shear
strain, so the last component is `C44` with no additional factor. Orthogonal
invariance reduces the cubic form to the two Lamé parameters. No positivity or
microscopic model for the stiffness is assumed. Sign reversals annihilate components
with odd multiplicity of an axis. Relabelling the remaining components gives the three
representatives. Comparing the longitudinal component before and after a 45-degree
rotation gives the isotropy relation, whose converse follows by contracting deltas.
-/

namespace Coelestis.Elasticity

open OMAI.PhyslibBridge.Elasticity

/-- Component form of invariance under the cube's signed permutation matrices. -/
def CubicInvariant (C : Stiffness) : Prop :=
  ∀ (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ), (∀ i, s i ^ 2 = 1) →
    ∀ a b c d, s a * s b * s c * s d * C (p a) (p b) (p c) (p d) = C a b c d

/-- Pull back all four Cartesian arguments by the rows of the coordinate transformation. -/
def rotateStiffness (Q : Matrix (Fin 3) (Fin 3) ℝ) (C : Stiffness) : Stiffness :=
  fun a b c d => ∑ i, ∑ j, ∑ k, ∑ l, Q a i * Q b j * Q c k * Q d l * C i j k l

/-- Invariance of the fourth-rank tensor under every orthogonal coordinate transformation. -/
def OrthogonallyInvariant (C : Stiffness) : Prop :=
  ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ), (∀ a b, (∑ i, Q a i * Q b i) = kron a b) →
    rotateStiffness Q C = C

private theorem relabelPair {a b u v : Fin 3} (hab : a ≠ b) (huv : u ≠ v) :
    ∃ p : Equiv.Perm (Fin 3), p a = u ∧ p b = v := by
  let p₁ := Equiv.swap u a
  let p₂ := Equiv.swap (p₁ b) v
  have ha : p₁ a = u := Equiv.swap_apply_right _ _
  have hbu : p₁ b ≠ u := fun h => hab (p₁.injective (ha.trans h.symm))
  exact ⟨p₁.trans p₂, (congrArg p₂ ha).trans (Equiv.swap_apply_of_ne_of_ne hbu.symm huv),
    Equiv.swap_apply_left _ _⟩

private theorem cubic_apply (c11 c12 c44 : ℝ) (a b c d : Fin 3) :
    cubic c11 c12 c44 a b c d =
      if a = b ∧ c = d then (if a = c then c11 else c12)
      else if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then c44 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [cubic, kron] <;> ring

private def multiplicity (i a b c d : Fin 3) : ℕ :=
  (if a = i then 1 else 0) + (if b = i then 1 else 0) +
    (if c = i then 1 else 0) + (if d = i then 1 else 0)

private theorem cubicOddMultiplicity :
    ∀ a b c d : Fin 3, ¬ (a = b ∧ c = d) → ¬ (a = c ∧ b = d) → ¬ (a = d ∧ b = c) →
      ∃ i : Fin 3, multiplicity i a b c d % 2 = 1 := by
  decide

private theorem flip_forces_zero {C : Stiffness} (hC : CubicInvariant C)
    (i a b c d : Fin 3)
    (hodd : multiplicity i a b c d % 2 = 1) :
    C a b c d = 0 := by
  have hsign : (if a = i then -1 else 1 : ℝ) * (if b = i then -1 else 1) *
      (if c = i then -1 else 1) * (if d = i then -1 else 1) = -1 := by
    unfold multiplicity at hodd
    split_ifs at hodd ⊢ <;> norm_num at *
  have h := hC (Equiv.refl _) (fun j => if j = i then -1 else 1)
    (fun j => by split <;> norm_num) a b c d
  simp only [Equiv.refl_apply, hsign, neg_one_mul] at h
  linarith

private theorem cubicInvariant_cubic (c11 c12 c44 : ℝ) :
    CubicInvariant (cubic c11 c12 c44) := by
  intro p s hs a b c d
  simp only [cubic_apply, p.injective.eq_iff]
  by_cases hNormal : a = b ∧ c = d
  · simp only [ite_eq_left hNormal]
    obtain ⟨rfl, rfl⟩ := hNormal
    have hsign : s a * s a * s c * s c = 1 := by
      calc
        _ = s a ^ 2 * s c ^ 2 := by ring
        _ = 1 := by rw [hs, hs, one_mul]
    rw [hsign, one_mul]
  · simp only [ite_eq_right hNormal]
    by_cases hShear : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
    · simp only [ite_eq_left hShear]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hShear
      · calc
          _ = s a ^ 2 * s b ^ 2 * c44 := by ring
          _ = c44 := by rw [hs, hs, one_mul, one_mul]
      · calc
          _ = s a ^ 2 * s b ^ 2 * c44 := by ring
          _ = c44 := by rw [hs, hs, one_mul, one_mul]
    · simp [hShear]

/-- Signed permutation invariance is equivalent to the three-constant cubic form. The
displayed tensor entries recover its three parameters uniquely. -/
theorem cubicInvariant_iff (C : Stiffness)
    (hMinor : ∀ a b c d, C a b c d = C b a c d ∧ C a b c d = C a b d c) :
    CubicInvariant C ↔ C = cubic (C 0 0 0 0) (C 0 0 1 1) (C 1 2 1 2) := by
  constructor
  · intro hC
    have perm (p : Equiv.Perm (Fin 3)) (a b c d : Fin 3) :
        C (p a) (p b) (p c) (p d) = C a b c d := by
      simpa using hC p (fun _ => 1) (fun _ => by norm_num) a b c d
    have longitudinal (a : Fin 3) : C a a a a = C 0 0 0 0 := by
      simpa using (perm (Equiv.swap a 0) a a a a).symm
    have mixed {a c : Fin 3} (hac : a ≠ c) : C a a c c = C 0 0 1 1 := by
      obtain ⟨p, hpa, hpc⟩ := relabelPair hac (by decide : (0 : Fin 3) ≠ 1)
      simpa only [hpa, hpc] using (perm p a a c c).symm
    have shear {a b : Fin 3} (hab : a ≠ b) : C a b a b = C 1 2 1 2 := by
      obtain ⟨p, hpa, hpb⟩ := relabelPair hab (by decide : (1 : Fin 3) ≠ 2)
      simpa only [hpa, hpb] using (perm p a b a b).symm
    funext a b c d
    rw [cubic_apply]
    split
    · next hNormal =>
      obtain ⟨rfl, rfl⟩ := hNormal
      split
      · next hac =>
        subst c
        exact longitudinal a
      · exact mixed ‹a ≠ c›
    · next hNormal =>
      split
      · next hShear =>
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hShear
        · exact shear (fun h => hNormal ⟨h, h⟩)
        · rw [(hMinor a b b a).2]
          exact shear (fun h => hNormal ⟨h, h.symm⟩)
      · next hShear =>
        obtain ⟨i, hodd⟩ := cubicOddMultiplicity a b c d hNormal
          (fun h => hShear (Or.inl h)) (fun h => hShear (Or.inr h))
        exact flip_forces_zero hC i a b c d hodd
  · intro h
    have h' := cubicInvariant_cubic (C 0 0 0 0) (C 0 0 1 1) (C 1 2 1 2)
    exact h ▸ h'

/-- A cubic stiffness is isotropic exactly when `C11 = C12 + 2 C44`. -/
theorem orthogonallyInvariant_cubic_iff (c11 c12 c44 : ℝ) :
    OrthogonallyInvariant (cubic c11 c12 c44) ↔ c11 = c12 + 2 * c44 := by
  constructor
  · intro h
    let t := Real.sqrt (1 / 2)
    have ht : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![t, -t, 0; t, t, 0; 0, 0, 1]
    have hQ (a b : Fin 3) : (∑ i, Q a i * Q b i) = kron a b := by
      fin_cases a <;> fin_cases b <;> simp [Q, kron, Fin.sum_univ_three] <;> nlinarith [ht]
    have hlong := congrFun (congrFun (congrFun (congrFun (h Q hQ) 0) 0) 0) 0
    have hrotate : rotateStiffness Q (cubic c11 c12 c44) 0 0 0 0 =
          (t ^ 2)^2 * (2 * c11 + 2 * c12 + 4 * c44) := by
      simp [rotateStiffness, Q, cubic, kron, Fin.sum_univ_three]
      ring
    rw [hrotate, ht] at hlong
    simp [cubic, kron] at hlong
    linarith
  · intro h
    rw [h, ← isotropic_eq_cubic]
    intro Q hQ
    funext a b c d
    calc
      _ = c12 * (∑ i, Q a i * Q b i) * (∑ i, Q c i * Q d i)
          + c44 * ((∑ i, Q a i * Q c i) * (∑ i, Q b i * Q d i)
          + (∑ i, Q a i * Q d i) * (∑ i, Q b i * Q c i)) := by
        simp [rotateStiffness, isotropic, kron, Fin.sum_univ_three]
        ring
      _ = _ := by simp [hQ, isotropic]

end Coelestis.Elasticity
