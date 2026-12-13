import CoelestisStatements.Correlation.LowdinPartitioning

/-!
# CR-06 · Brillouin–Wigner perturbation theory (statement)

**Theory.** Split `H = H₀ + V` with a reference state `|0⟩` that is an eigenvector of `H₀`,
`H₀ |0⟩ = E₀ |0⟩`, and let `P = |0⟩⟨0|`, `Q = 1 − P`. Brillouin–Wigner (BW) perturbation theory
writes an exact eigenpair `H Ψ = E Ψ`, in intermediate normalization `⟨0|Ψ⟩ = 1`, as
* the **energy equation** `E = E₀ + ⟨0|V|0⟩ + ⟨0|V Q (E − QHQ)⁻¹ Q V|0⟩`, an implicit equation in
  which the exact energy `E` appears in the denominators, and
* the **wavefunction** `Ψ = |0⟩ + (E − QHQ)⁻¹ Q V |0⟩`.

Expanding `(E − QHQ)⁻¹ = (E − QH₀Q − QVQ)⁻¹` in powers of `R₀(E) V` with
`R₀(E) = Q (E − H₀)⁻¹ Q` gives the BW series, whose leading term is the second-order expression
`E₀ + V₀₀ + Σ_{n≠0} |V_n0|² / (E − E_n⁽⁰⁾)`. Replacing `E` by `E₀` in this second-order
expression gives the standard Rayleigh–Schrödinger (RS) expression through second order when
the reference energy is nondegenerate. The formal identity below is algebraic and does not
establish the physical RS formula at a zero denominator.

This file states the **finite-basis, exact (implicit) version**, which is Löwdin partitioning
(CR-03) with the one-dimensional model space `P = span{|0⟩}`:
1. (CR-06.1–06.3) If `E` is not an eigenvalue of `QHQ`: `H Ψ = E Ψ` with `⟨0|Ψ⟩ = 1` iff `E` solves
   the BW energy equation and `Ψ` is the BW wavefunction. In particular every exact eigenpair
   satisfies the energy equation, and conversely every root `E` of the energy equation is an
   eigenvalue with eigenvector `Ψ(E)`.
2. (CR-06.4) The right-hand side of the energy equation is the `(0,0)` entry of Löwdin's effective
   Hamiltonian `H_eff(E)` (CR-03).
3. (CR-06.5, 06.6) For every order `N`, the BW series truncated after `N` terms plus an explicit
   exact remainder equals the level shift (finite matrix identity; no convergence is claimed).
4. (CR-06.7–06.10) If `H₀` is diagonal on `Q`, `QH₀Q = diag(E_n⁽⁰⁾)`, and `E ≠ E_n⁽⁰⁾`, the leading
   term is `Σ_n V_0n V_n0 / (E − E_n⁽⁰⁾)` (`= Σ_n |V_n0|² / (E − E_n⁽⁰⁾)` for Hermitian `V`); an exact
   eigenpair satisfies the second-order BW equation up to the explicit remainder
   `⟨0|V R₀(E) V_QQ (E − QHQ)⁻¹ V|0⟩`, and if `QVQ = 0` second-order BW is exact.
5. (CR-06.11) Replacing `E` by `E₀` in the second-order BW expression gives a formal algebraic
   identity; its standard RS interpretation requires nonzero energy denominators.
6. (CR-06.12) Two-level system `H = [[a, b], [b̄, d]]`, `E ≠ d`: `E` is an eigenvalue iff
   `E = a + |b|² / (E − d)`, so second-order BW is the exact secular equation.

**Setting.** Matrices over `ℂ` on the index type `Unit ⊕ Q`, `Q` an arbitrary finite type: the
first summand is the reference state `|0⟩` (`refState Q = (1, 0)`), the second the complement space
`Q` (any finite basis can be ordered this way). `H₀` is a Hermitian matrix with
`H₀ *ᵥ refState Q = E₀ • refState Q`; `V` is an arbitrary complex matrix (Hermiticity of `V` is
assumed only in CR-06.10). `QHQ` is the complement block `(H₀ + V).toBlocks₂₂` and
`(E − QHQ)⁻¹` is Mathlib's matrix inverse `qResolvent`; the hypothesis
`(E • 1 - (H₀ + V).toBlocks₂₂).det ≠ 0` says that `E` is not an eigenvalue of `QHQ`.
`⟨0|V|n⟩ = couplingTo V n`, `⟨n|V|0⟩ = couplingFrom V n`. Intermediate normalization is
`Ψ (Sum.inl ()) = 1`. Energies are complex (for Hermitian `H` the eigenvalues are real).
`effHam` is the definition of CR-03 (`Correlation.LowdinPartitioning`).

**Not covered here.** Convergence of the infinite BW series and its radius of convergence;
multi-reference (degenerate, `dim P > 1`) BW; the counting and location of the roots of the
implicit energy equation between the poles `E_n⁽⁰⁾`; the infinite-dimensional (operator) setting;
the lack of size extensivity of truncated BW (and its a posteriori corrections); RS perturbation
theory at higher orders and its relation to Møller–Plesset (CR-04).

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/Correlation/BrillouinWigner.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
-/

namespace Coelestis.Correlation

open Matrix

/-- The reference state `|0⟩ = (1, 0)` on `Unit ⊕ Q`: the model space is the first summand. -/
def refState (Q : Type*) : Unit ⊕ Q → ℂ := Sum.elim (fun _ => 1) 0

/-- The couplings `⟨0|V|n⟩` from the reference state to the complement states `n ∈ Q`. -/
def couplingTo {Q : Type*} (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) : Q → ℂ :=
  fun n => V (Sum.inl ()) (Sum.inr n)

/-- The couplings `⟨n|V|0⟩` from the complement states `n ∈ Q` to the reference state. -/
def couplingFrom {Q : Type*} (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) : Q → ℂ :=
  fun n => V (Sum.inr n) (Sum.inl ())

/-- The `Q`-space resolvent `(E − QHQ)⁻¹`, with `QHQ = H_QQ` the complement block of `H`. -/
noncomputable def qResolvent {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E : ℂ) : Matrix Q Q ℂ :=
  (E • (1 : Matrix Q Q ℂ) - H.toBlocks₂₂)⁻¹

/-- The Brillouin–Wigner **level shift** beyond first order,
`⟨0| V Q (E − Q H Q)⁻¹ Q V |0⟩` with `H = H₀ + V`. -/
noncomputable def bwLevelShift {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E : ℂ) : ℂ :=
  couplingTo V ⬝ᵥ (qResolvent (H₀ + V) E *ᵥ couplingFrom V)

/-- The Brillouin–Wigner wavefunction in intermediate normalization,
`Ψ(E) = |0⟩ + Q (E − Q H Q)⁻¹ Q V |0⟩`. -/
noncomputable def bwWave {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E : ℂ) : Unit ⊕ Q → ℂ :=
  Sum.elim (fun _ => 1) (qResolvent (H₀ + V) E *ᵥ couplingFrom V)

/-- The second-order Brillouin–Wigner energy expression
`E₀ + V₀₀ + Σ_n V_0n V_n0 / (E − E_n⁽⁰⁾)`, where `e n = E_n⁽⁰⁾` are the unperturbed energies of
the complement states. -/
noncomputable def bwSecondOrder {Q : Type*} [Fintype Q] (E₀ : ℂ) (e : Q → ℂ)
    (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E : ℂ) : ℂ :=
  E₀ + V (Sum.inl ()) (Sum.inl ()) +
    ∑ n, V (Sum.inl ()) (Sum.inr n) * V (Sum.inr n) (Sum.inl ()) / (E - e n)

/-- The Rayleigh–Schrödinger energy through second order,
`E₀ + V₀₀ + Σ_n V_0n V_n0 / (E₀ − E_n⁽⁰⁾)`. -/
noncomputable def rsSecondOrder {Q : Type*} [Fintype Q] (E₀ : ℂ) (e : Q → ℂ)
    (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) : ℂ :=
  E₀ + V (Sum.inl ()) (Sum.inl ()) +
    ∑ n, V (Sum.inl ()) (Sum.inr n) * V (Sum.inr n) (Sum.inl ()) / (E₀ - e n)

/-! ### 1. The exact Brillouin–Wigner energy equation and its converse -/

/-- **CR-06.1 (exact Brillouin–Wigner equations).** Let `H₀` be Hermitian with
`H₀ |0⟩ = E₀ |0⟩`, and let `E` not be an eigenvalue of `QHQ = H_QQ` for `H = H₀ + V`. Then `Ψ` is an
eigenvector of `H` with eigenvalue `E` in intermediate normalization `⟨0|Ψ⟩ = 1` iff `E` solves the
Brillouin–Wigner equation `E = E₀ + ⟨0|V|0⟩ + ⟨0|V Q (E − QHQ)⁻¹ Q V|0⟩` and
`Ψ = |0⟩ + (E − QHQ)⁻¹ Q V |0⟩`. -/
theorem bw_eigen_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (E : ℂ)
    (hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0) (Ψ : Unit ⊕ Q → ℂ) :
    ((H₀ + V) *ᵥ Ψ = E • Ψ ∧ Ψ (Sum.inl ()) = 1) ↔
      (E = E₀ + V (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀ V E ∧ Ψ = bwWave H₀ V E) := by
  sorry

/-- **CR-06.2 (Brillouin–Wigner energy equation).** An exact eigenpair `H Ψ = E Ψ` with
`⟨0|Ψ⟩ = 1` and `E` not an eigenvalue of `QHQ` satisfies
`E = E₀ + ⟨0|V|0⟩ + ⟨0|V Q (E − QHQ)⁻¹ Q V|0⟩`. -/
theorem bw_energy {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (E : ℂ)
    (hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0) (Ψ : Unit ⊕ Q → ℂ)
    (hΨ : (H₀ + V) *ᵥ Ψ = E • Ψ) (hnorm : Ψ (Sum.inl ()) = 1) :
    E = E₀ + V (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀ V E := by
  sorry

/-- **CR-06.3 (converse: a root gives an eigenvector).** If `E` (not an eigenvalue of `QHQ`)
solves the Brillouin–Wigner equation, then `Ψ = |0⟩ + (E − QHQ)⁻¹ Q V |0⟩` is an eigenvector of
`H = H₀ + V` with eigenvalue `E`, in intermediate normalization. -/
theorem bw_wave_eigen {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (E : ℂ)
    (hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0)
    (hroot : E = E₀ + V (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀ V E) :
    (H₀ + V) *ᵥ bwWave H₀ V E = E • bwWave H₀ V E ∧ bwWave H₀ V E (Sum.inl ()) = 1 := by
  sorry

/-- **CR-06.4 (link to Löwdin partitioning, CR-03).** With the one-dimensional model space
`P = span{|0⟩}`, the right-hand side of the Brillouin–Wigner equation is Löwdin's effective
Hamiltonian `H_eff(E) = H_PP + H_PQ (E − H_QQ)⁻¹ H_QP` of `H = H₀ + V`. -/
theorem bw_effHam {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (E : ℂ) :
    effHam (H₀ + V).toBlocks₁₁ (H₀ + V).toBlocks₁₂ (H₀ + V).toBlocks₂₁ (H₀ + V).toBlocks₂₂ E () () =
      E₀ + V (Sum.inl ()) (Sum.inl ()) + bwLevelShift H₀ V E := by
  sorry

/-! ### 2. The Brillouin–Wigner series with exact remainder -/

/-- **CR-06.5 (resolvent expansion with exact remainder).** For invertible `A` and `A − W`,
`(A − W)⁻¹ = Σ_{k<N} (A⁻¹ W)ᵏ A⁻¹ + (A⁻¹ W)ᴺ (A − W)⁻¹` for every `N`. With `A = E − QH₀Q` and
`W = QVQ` this generates the Brillouin–Wigner series. -/
theorem bw_resolvent_expansion {Q : Type*} [Fintype Q] [DecidableEq Q] (A W : Matrix Q Q ℂ)
    (hA : A.det ≠ 0) (hAW : (A - W).det ≠ 0) (N : ℕ) :
    (A - W)⁻¹ = ∑ k ∈ Finset.range N, (A⁻¹ * W) ^ k * A⁻¹ + (A⁻¹ * W) ^ N * (A - W)⁻¹ := by
  sorry

/-- **CR-06.6 (Brillouin–Wigner series for the level shift, exact remainder).** With
`R₀(E) = (E − QH₀Q)⁻¹`, for every order `N`,
`⟨0|V Q (E − QHQ)⁻¹ Q V|0⟩ = Σ_{k<N} ⟨0|V (R₀ V_QQ)ᵏ R₀ V|0⟩ + ⟨0|V (R₀ V_QQ)ᴺ (E − QHQ)⁻¹ V|0⟩`;
the `k`-th term is the Brillouin–Wigner energy of order `k + 2`. -/
theorem bw_levelShift_series {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (E : ℂ)
    (hE₀ : (E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂).det ≠ 0)
    (hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0) (N : ℕ) :
    bwLevelShift H₀ V E =
      ∑ k ∈ Finset.range N, couplingTo V ⬝ᵥ
          ((((E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂)⁻¹ * V.toBlocks₂₂) ^ k *
            (E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂)⁻¹) *ᵥ couplingFrom V) +
        couplingTo V ⬝ᵥ
          ((((E • (1 : Matrix Q Q ℂ) - H₀.toBlocks₂₂)⁻¹ * V.toBlocks₂₂) ^ N *
            qResolvent (H₀ + V) E) *ᵥ couplingFrom V) := by
  sorry

/-! ### 3. Second-order Brillouin–Wigner -/

/-- **CR-06.7 (the leading term is the second-order sum).** If `QH₀Q = diag(E_n⁽⁰⁾)` and `E`
differs from every `E_n⁽⁰⁾`, then `⟨0|V R₀(E) V|0⟩ = Σ_n V_0n V_n0 / (E − E_n⁽⁰⁾)`. -/
theorem bw_secondOrder_term {Q : Type*} [Fintype Q] [DecidableEq Q]
    (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (e : Q → ℂ) (E : ℂ) (hE : ∀ n, E ≠ e n) :
    couplingTo V ⬝ᵥ ((E • (1 : Matrix Q Q ℂ) - diagonal e)⁻¹ *ᵥ couplingFrom V) =
      ∑ n, V (Sum.inl ()) (Sum.inr n) * V (Sum.inr n) (Sum.inl ()) / (E - e n) := by
  sorry

/-- **CR-06.8 (second-order Brillouin–Wigner plus exact remainder).** With `QH₀Q = diag(E_n⁽⁰⁾)`
and `E` different from every `E_n⁽⁰⁾` and not an eigenvalue of `QHQ`, an exact eigenpair in
intermediate normalization satisfies
`E = E₀ + V₀₀ + Σ_n V_0n V_n0 / (E − E_n⁽⁰⁾) + ⟨0|V R₀(E) V_QQ (E − QHQ)⁻¹ V|0⟩`. -/
theorem bw_secondOrder_remainder {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (e : Q → ℂ) (hdiag : H₀.toBlocks₂₂ = diagonal e)
    (E : ℂ) (hEn : ∀ n, E ≠ e n)
    (hE : (E • (1 : Matrix Q Q ℂ) - (H₀ + V).toBlocks₂₂).det ≠ 0) (Ψ : Unit ⊕ Q → ℂ)
    (hΨ : (H₀ + V) *ᵥ Ψ = E • Ψ) (hnorm : Ψ (Sum.inl ()) = 1) :
    E = bwSecondOrder E₀ e V E +
      couplingTo V ⬝ᵥ (((E • (1 : Matrix Q Q ℂ) - diagonal e)⁻¹ * V.toBlocks₂₂ *
        qResolvent (H₀ + V) E) *ᵥ couplingFrom V) := by
  sorry

/-- **CR-06.9 (second order is exact when `V` has no `Q`–`Q` block).** If `QH₀Q = diag(E_n⁽⁰⁾)`,
`QVQ = 0` and `E` differs from every `E_n⁽⁰⁾`, then `H = H₀ + V` has an eigenvector with eigenvalue
`E` in intermediate normalization iff `E = E₀ + V₀₀ + Σ_n V_0n V_n0 / (E − E_n⁽⁰⁾)`. -/
theorem bw_secondOrder_exact {Q : Type*} [Fintype Q] [DecidableEq Q]
    (H₀ V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hH₀ : H₀.IsHermitian) (E₀ : ℂ)
    (h0 : H₀ *ᵥ refState Q = E₀ • refState Q) (e : Q → ℂ) (hdiag : H₀.toBlocks₂₂ = diagonal e)
    (hVQQ : V.toBlocks₂₂ = 0) (E : ℂ) (hEn : ∀ n, E ≠ e n) :
    (∃ Ψ : Unit ⊕ Q → ℂ, (H₀ + V) *ᵥ Ψ = E • Ψ ∧ Ψ (Sum.inl ()) = 1) ↔
      E = bwSecondOrder E₀ e V E := by
  sorry

/-- **CR-06.10 (Hermitian form of the second-order term).** For Hermitian `V`,
`V_0n V_n0 = |V_n0|²`, so the second-order expression is `E₀ + V₀₀ + Σ_n |V_n0|² / (E − E_n⁽⁰⁾)`. -/
theorem bwSecondOrder_hermitian {Q : Type*} [Fintype Q] (E₀ : ℂ) (e : Q → ℂ)
    (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) (hV : V.IsHermitian) (E : ℂ) :
    bwSecondOrder E₀ e V E = E₀ + V (Sum.inl ()) (Sum.inl ()) +
      ∑ n, (Complex.normSq (V (Sum.inr n) (Sum.inl ())) : ℂ) / (E - e n) := by
  sorry

/-! ### 4. Relation to Rayleigh–Schrödinger -/

/-- **CR-06.11 (relation to Rayleigh–Schrödinger).** Replacing the exact energy `E` in the
second-order Brillouin–Wigner denominators by `E₀` gives the Rayleigh–Schrödinger energy through
second order, `E₀ + V₀₀ + Σ_n V_0n V_n0 / (E₀ − E_n⁽⁰⁾)` (a definitional identity). -/
theorem bwSecondOrder_at_E₀ {Q : Type*} [Fintype Q] (E₀ : ℂ) (e : Q → ℂ)
    (V : Matrix (Unit ⊕ Q) (Unit ⊕ Q) ℂ) :
    bwSecondOrder E₀ e V E₀ = rsSecondOrder E₀ e V := by
  sorry

/-! ### 5. The two-level system -/

/-- **CR-06.12 (two-level system).** For `H = [[a, b], [b̄, d]]` and `E ≠ d`, `E` is an
eigenvalue of `H` iff `E = a + |b|² / (E − d)`: second-order Brillouin–Wigner is exact. -/
theorem bw_two_level (a b d E : ℂ) (hEd : E ≠ d) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ !![a, b; star b, d] *ᵥ v = E • v) ↔
      E = a + b * star b / (E - d) := by
  sorry

end Coelestis.Correlation
