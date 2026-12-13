import Coelestis.Relativistic.KramersFock

/-!
# RQ-11 · Kramers doublet test

On two complex coordinates take time reversal to be `(z, w) ↦ (-conj w, conj z)` and
the Fock operator to be twice the identity. The standard basis is a Kramers pair, its
Fock matrix has diagonal blocks equal to 2 and off-diagonal blocks equal to 0, and the
eigenspace at 2 has dimension exactly 2.
-/

namespace Coelestis.Relativistic.Test

open Matrix Module
open scoped ComplexConjugate InnerProductSpace

private abbrev Doublet := EuclideanSpace ℂ (Unit ⊕ Unit)
private def left : Unit ⊕ Unit := Sum.inl ()
private def right : Unit ⊕ Unit := Sum.inr ()

private noncomputable def timeReversal : Doublet →ₗᵢ⋆[ℂ] Doublet where
  toFun v := WithLp.toLp 2 (Sum.elim (fun _ => -conj (v right)) (fun _ => conj (v left)))
  map_add' v w := by
    ext (i | i) <;> simp [add_comm]
  map_smul' c v := by
    ext (i | i) <;> simp [mul_neg]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, left, right, add_comm]

private theorem timeReversal_sq (v : Doublet) : timeReversal (timeReversal v) = -v := by
  ext (i | i) <;> cases i <;> simp [timeReversal, left, right]

private noncomputable def doubletFock : Module.End ℂ Doublet := (2 : ℂ) • LinearMap.id

private theorem doubletFock_symmetric : doubletFock.IsSymmetric := by
  intro x y
  simp [doubletFock, inner_smul_left, inner_smul_right, starRingEnd_apply]

private theorem doubletFock_commutes (v : Doublet) :
    doubletFock (timeReversal v) = timeReversal (doubletFock v) := by
  simp [doubletFock, map_smulₛₗ, starRingEnd_apply]

private noncomputable def pairedBasis : OrthonormalBasis (Unit ⊕ Unit) ℂ Doublet :=
  EuclideanSpace.basisFun (Unit ⊕ Unit) ℂ

private theorem pairedBasis_pair (i : Unit) :
    pairedBasis (Sum.inr i) = timeReversal (pairedBasis (Sum.inl i)) := by
  cases i
  ext (j | j) <;> cases j <;>
    simp [pairedBasis, EuclideanSpace.basisFun_apply,
      timeReversal, left, right]

/-- The concrete doublet satisfies every block theorem hypothesis. -/
example :
    (fun i j => ⟪pairedBasis i, doubletFock (pairedBasis j)⟫_ℂ :
      Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) =
    Matrix.fromBlocks (fun _ _ : Unit => 2) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 2) := by
  have hBlocks := (kramers_fock_blocks doubletFock doubletFock_symmetric timeReversal
    timeReversal_sq doubletFock_commutes pairedBasis pairedBasis_pair).1
  rw [hBlocks]
  ext (i | i) (j | j) <;> cases i <;> cases j <;>
    simp [Matrix.fromBlocks, Matrix.map, doubletFock, pairedBasis, inner_smul_right,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_ofNat]

/-- The tested eigenvalue has exactly one Kramers pair. -/
example : finrank ℂ (doubletFock.eigenspace 2) = 2 := by
  have hTop : doubletFock.eigenspace 2 = ⊤ := by
    ext v
    simp [doubletFock]
  rw [hTop, finrank_top, finrank_euclideanSpace]
  simp

end Coelestis.Relativistic.Test
