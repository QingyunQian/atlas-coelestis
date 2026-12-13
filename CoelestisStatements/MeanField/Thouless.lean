import QM.ManyBody.RDM
import QM.ManyBody.ModeRotation
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# MF-06 · Thouless theorem (statement)

**Theory (Thouless 1960).** Fix a reference determinant `|Φ₀⟩ = c₁† ⋯ c_N† |∅⟩` with occupied
orbitals `i` and virtual orbitals `a`. Every `N`-electron Slater determinant `|Φ⟩` that is not
orthogonal to `|Φ₀⟩` can be written as

  `|Φ⟩ = c · exp(T₁) |Φ₀⟩`,  `T₁ = Σ_{a,i} t_ai c_a† c_i`,

for a nonzero number `c` and a unique amplitude matrix `t ∈ ℂ^{vir × occ}`; explicitly, if the
orbitals of `|Φ⟩` have coefficient matrix `C = (C_occ; C_vir)`, then `t = C_vir C_occ⁻¹` and
`c = det C_occ = ⟨Φ₀|Φ⟩`. Conversely every `exp(T₁)|Φ₀⟩` is (after normalization) a single
determinant.
The key identity is `exp(T₁)|Φ₀⟩ = Π_i (c_i† + Σ_a t_ai c_a†)|∅⟩`: the determinant of the
non-orthogonal orbitals `e_i + Σ_a t_ai e_a`. Because `(c_a† c_i)² = 0` and the `c_a† c_i` commute,
`exp(T₁) = Π_{ai} (1 + t_ai c_a† c_i)` exactly.

**Setting.** Second quantization in the vendored `lean_dft` library (catalogue entries MB-02, MB-03,
MB-07), with `M = N + V` spin orbitals (modes):

* modes `0, …, N-1` (`Fin.castAdd V i`) are the occupied orbitals of the reference, modes
  `N, …, N+V-1` (`Fin.natAdd N a`) the virtual ones; any reference determinant can be brought to
  this form by an orbital rotation (`QM.ManyBody.modeRot`);
* Fock-space vectors are functions `Finset (Fin (N + V)) → ℂ` on occupation patterns (as a Hilbert
  space, `QM.ManyBody.Fock (N + V)` via `WithLp.toLp 2`); operators are matrices
  `QM.ManyBody.FockOp (N + V)` acting by `*ᵥ`; `QM.ManyBody.cre`, `QM.ManyBody.ann` are `c†`, `c`;
* `QM.ManyBody.strV Φ = c†(φ₀) ⋯ c†(φ_{N-1}) |∅⟩` is the Slater determinant of the orbitals
  `Φ 0, …, Φ (N-1)` (coefficient vectors `Fin (N + V) → ℂ`), not necessarily orthonormal;
* `NormedSpace.exp` is the matrix exponential (power series) of a Fock-space operator;
* overlaps are `star v ⬝ᵥ w = ⟨v|w⟩`; `QM.ManyBody.IsNState N Ψ` is a normalized `N`-electron state
  and `QM.ManyBody.rdm1 Ψ` its one-particle density matrix (MB-07: a normalized `N`-electron state
  is a single determinant iff `γ² = γ`).

**Not covered here.** Thouless' stability conditions (MF-07) and the Hartree–Fock energy; real
(rather than complex) amplitudes; infinite-dimensional one-particle spaces; quasiparticle (HFB)
vacua; the coupled-cluster use of `exp(T₁)` beyond the single-determinant identity.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/MeanField/Thouless.lean` under the same names, and `lake comparator`
checks that they prove exactly these statements.
-/

namespace Coelestis.MeanField

open Matrix QM.ManyBody

/-- The occupied reference orbitals `e_i`, `i ∈ occ = {0, …, N-1}`, in `N + V` spin orbitals. -/
noncomputable def refOrb (N V : ℕ) (i : Fin N) : Fin (N + V) → ℂ := Pi.single (Fin.castAdd V i) 1

/-- The reference determinant `|Φ₀⟩ = c₀† c₁† ⋯ c_{N-1}† |∅⟩` (lowest `N` modes occupied). -/
noncomputable def refDet (N V : ℕ) : Finset (Fin (N + V)) → ℂ := strV (refOrb N V)

/-- The single excitation operator `E_ai = c_a† c_i`, virtual `a` (mode `N + a`), occupied `i`. -/
noncomputable def excOp {N V : ℕ} (a : Fin V) (i : Fin N) : FockOp (N + V) :=
  cre (Fin.natAdd N a) * ann (Fin.castAdd V i)

/-- The single-excitation cluster operator `T₁ = Σ_{a,i} t_ai c_a† c_i`. -/
noncomputable def clusterOp {N V : ℕ} (t : Matrix (Fin V) (Fin N) ℂ) : FockOp (N + V) :=
  ∑ a, ∑ i, t a i • excOp a i

/-- The Thouless orbitals `φ̃_i = e_i + Σ_a t_ai e_a`. -/
noncomputable def thoulessOrb {N V : ℕ} (t : Matrix (Fin V) (Fin N) ℂ) (i : Fin N) :
    Fin (N + V) → ℂ :=
  Pi.single (Fin.castAdd V i) 1 + ∑ a, t a i • Pi.single (Fin.natAdd N a) 1

/-- The occupied block `C_occ` of the orbital coefficient matrix: `(C_occ)_ib = φ_b(i)`. -/
def occBlock {N V : ℕ} (Φ : Fin N → Fin (N + V) → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i b => Φ b (Fin.castAdd V i)

/-- The virtual block `C_vir` of the orbital coefficient matrix: `(C_vir)_ab = φ_b(N + a)`. -/
def virBlock {N V : ℕ} (Φ : Fin N → Fin (N + V) → ℂ) : Matrix (Fin V) (Fin N) ℂ :=
  Matrix.of fun a b => Φ b (Fin.natAdd N a)

variable {N V : ℕ}

/-- **MF-06.1 (nilpotency).** A single excitation squares to zero: `(c_a† c_i)² = 0` for every
virtual `a` and occupied `i`. -/
theorem excOp_mul_self (a : Fin V) (i : Fin N) : excOp a i * excOp a i = 0 := by
  sorry

/-- **MF-06.2 (commutation).** Occupied-to-virtual excitations commute:
`[c_a† c_i, c_b† c_j] = 0` for virtual `a, b` and occupied `i, j`. -/
theorem excOp_commute (a b : Fin V) (i j : Fin N) :
    excOp a i * excOp b j = excOp b j * excOp a i := by
  sorry

/-- **MF-06.3 (the exponential series terminates).** `exp(s c_a† c_i) = 1 + s c_a† c_i`. -/
theorem exp_smul_excOp (s : ℂ) (a : Fin V) (i : Fin N) :
    NormedSpace.exp (s • excOp a i) = 1 + s • excOp a i := by
  sorry

/-- **MF-06.4 (exp(T₁) as a finite product).** For any ordering `L` of all pairs `(a, i)` (each
pair exactly once), `exp(T₁) = Π_{(a,i) ∈ L} (1 + t_ai c_a† c_i)`. -/
theorem exp_clusterOp_eq_prod (t : Matrix (Fin V) (Fin N) ℂ) (L : List (Fin V × Fin N))
    (hL : L.Nodup) (hall : ∀ p, p ∈ L) :
    NormedSpace.exp (clusterOp t) = (L.map fun p => 1 + t p.1 p.2 • excOp p.1 p.2).prod := by
  sorry

/-- **MF-06.5 (Thouless state is a determinant of Thouless orbitals).**
`exp(T₁)|Φ₀⟩ = Π_i (c_i† + Σ_a t_ai c_a†)|∅⟩`, the creation string of the orbitals
`e_i + Σ_a t_ai e_a`. -/
theorem exp_clusterOp_mulVec_refDet (t : Matrix (Fin V) (Fin N) ℂ) :
    NormedSpace.exp (clusterOp t) *ᵥ refDet N V = strV (thoulessOrb t) := by
  sorry

/-- **MF-06.6 (overlap with the reference).** `⟨Φ₀ | c†(φ₀) ⋯ c†(φ_{N-1})|∅⟩ = det C_occ`; in
particular `⟨Φ₀|Φ⟩ ≠ 0` iff the occupied block of the orbital coefficients is invertible. -/
theorem refDet_overlap (Φ : Fin N → Fin (N + V) → ℂ) :
    star (refDet N V) ⬝ᵥ strV Φ = (occBlock Φ).det := by
  sorry

/-- **MF-06.7 (Thouless amplitudes).** If `det C_occ ≠ 0`, then
`c†(φ₀) ⋯ c†(φ_{N-1})|∅⟩ = c · exp(T₁(t))|Φ₀⟩` holds exactly for `t = C_vir C_occ⁻¹` and
`c = det C_occ`. -/
theorem thouless_amplitudes (Φ : Fin N → Fin (N + V) → ℂ) (hdet : (occBlock Φ).det ≠ 0)
    (t : Matrix (Fin V) (Fin N) ℂ) (c : ℂ) :
    strV Φ = c • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V) ↔
      t = virBlock Φ * (occBlock Φ)⁻¹ ∧ c = (occBlock Φ).det := by
  sorry

/-- **MF-06.8 (Thouless theorem).** Every Slater determinant `|Φ⟩ = c†(φ₀) ⋯ c†(φ_{N-1})|∅⟩` with
`⟨Φ₀|Φ⟩ ≠ 0` is `c · exp(T₁)|Φ₀⟩` for a nonzero `c` and a unique amplitude matrix `t`. (The orbitals
need not be orthonormal.) -/
theorem thouless_theorem (Φ : Fin N → Fin (N + V) → ℂ)
    (hOv : star (refDet N V) ⬝ᵥ strV Φ ≠ 0) :
    ∃! t : Matrix (Fin V) (Fin N) ℂ, ∃ c : ℂ, c ≠ 0 ∧
      strV Φ = c • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V) := by
  sorry

/-- **MF-06.9 (Thouless theorem for normalized determinants).** A normalized `N`-electron state `Ψ`
that is a single determinant (idempotent one-particle density matrix, MB-07) and is not orthogonal
to `|Φ₀⟩` equals `c · exp(T₁)|Φ₀⟩` for a nonzero `c` and a unique `t`. -/
theorem thouless_slater_state {Ψ : Fock (N + V)} (hΨ : IsNState N Ψ)
    (hIdem : rdm1 Ψ * rdm1 Ψ = rdm1 Ψ)
    (hOv : inner ℂ (WithLp.toLp 2 (refDet N V) : Fock (N + V)) Ψ ≠ 0) :
    ∃! t : Matrix (Fin V) (Fin N) ℂ, ∃ c : ℂ, c ≠ 0 ∧
      Ψ = c • WithLp.toLp 2 (NormedSpace.exp (clusterOp t) *ᵥ refDet N V) := by
  sorry

/-- **MF-06.10 (converse).** For every `t`, `exp(T₁)|Φ₀⟩ = c · c†(ξ₀) ⋯ c†(ξ_{N-1})|∅⟩` for
orthonormal orbitals `ξ` and some `c ≠ 0`; the rescaled state `c⁻¹ exp(T₁)|Φ₀⟩` is a normalized
`N`-electron state with idempotent one-particle density matrix (a single determinant, MB-07). -/
theorem thouless_state_isSlater (t : Matrix (Fin V) (Fin N) ℂ) :
    ∃ Ξ : Fin N → Fin (N + V) → ℂ, (∀ a b, star (Ξ a) ⬝ᵥ Ξ b = if a = b then 1 else 0) ∧
      ∃ c : ℂ, c ≠ 0 ∧ NormedSpace.exp (clusterOp t) *ᵥ refDet N V = c • strV Ξ ∧
        IsNState N
          (WithLp.toLp 2 (c⁻¹ • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V)) : Fock (N + V)) ∧
        rdm1 (WithLp.toLp 2 (c⁻¹ • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V)) : Fock (N + V)) *
            rdm1 (WithLp.toLp 2 (c⁻¹ • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V))) =
          rdm1 (WithLp.toLp 2 (c⁻¹ • (NormedSpace.exp (clusterOp t) *ᵥ refDet N V))) := by
  sorry

end Coelestis.MeanField
