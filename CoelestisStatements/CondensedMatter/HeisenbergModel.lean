import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Field

/-!
# CD-01 · Heisenberg exchange model (statement)

**Theory.** The spin-½ Heisenberg model `H = −J Σ_{(i,j) ∈ E} S_i · S_j` on a finite graph is
invariant under global SU(2) spin rotations: it commutes with each total-spin component
`S_tot^a` (`a = x, y, z`) and therefore with `S_tot²`, so total spin is conserved. Through the
Dirac identity `S_i · S_j = (2 P_ij − 1)/4`, with `P_ij` the operator exchanging the spins of
sites `i` and `j`, it is a sum of permutation operators. For the ferromagnet `J ≥ 0` the fully
polarized state `|↑…↑⟩` (which has maximal `S_tot^z = N/2`) is an eigenstate with energy
`−J |E| / 4`, every state has energy at least `−J |E| / 4` in the sense of the quadratic form, and
the states `(S_tot⁻)ᵏ |↑…↑⟩` of the same multiplet have the same energy.

**Setting.** `N` spin-½ sites; the Hilbert space is `(Fin N → Fin 2) → ℂ`, of dimension `2^N`,
with configuration `s` and `s i = 0` meaning spin up (`S^z = +1/2`). Spin operators `S^a = σ^a/2`
(`ħ = 1`) act on one site through `siteOp`. The graph is a finite edge set
`E : Finset (Fin N × Fin N)`; each listed edge is one bond, so a pair listed in both orders
counts twice. The hypothesis `∀ e ∈ E, e.1 ≠ e.2` (no self-loops) is explicit in every theorem
about `H`; the sign of `J` is a hypothesis (`0 ≤ J`) only in the lower bound. The quadratic form is
`⟨ψ, Hψ⟩ = Σ_s conj(ψ s) (Hψ)(s)` with `‖ψ‖² = Σ_s |ψ s|²`; the lower bound is stated for its real
part. SU(2) invariance is stated at the level of the generators (commutation with `S_tot^a`), not
for the group action `exp(−i θ n · S_tot)`.

**Not covered here.** That the lowered states `(S_tot⁻)ᵏ |↑…↑⟩` are nonzero for `k ≤ N`, the
value `S_tot² = (N/2)(N/2 + 1)` on the multiplet, uniqueness of the ferromagnetic ground
multiplet on a connected graph, the antiferromagnet and the Lieb–Mattis theorem, spin waves
(magnons), the Bethe ansatz (CD-04) and spin `S > 1/2`. The vendored LeanCondensedMatter
`Models.Heisenberg` treats the uniform ferromagnetic ring (polarized eigenstate and positivity
of `H − E₀`); this entry is the general finite graph with total-spin conservation.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/CondensedMatter/HeisenbergModel.lean` under the same names.
-/

namespace Coelestis.CondensedMatter

open Function Finset

/-- Basis configurations of `N` spin-½ sites: `s i = 0` is spin up, `s i = 1` spin down. -/
abbrev Config (N : ℕ) := Fin N → Fin 2

/-- Spin-½ matrices `Sᵃ = σᵃ / 2` for `a = x, y, z` (indices `0, 1, 2`), `ħ = 1`. -/
noncomputable def spinHalf : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1 / 2; 1 / 2, 0], !![0, -Complex.I / 2; Complex.I / 2, 0], !![1 / 2, 0; 0, -1 / 2]]

/-- The single-site operator `A` acting on site `i` of the `2^N`-dimensional space:
`(A_i ψ)(s) = Σ_b A_{s_i b} ψ(s with s_i := b)`. -/
noncomputable def siteOp {N : ℕ} (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (Config N → ℂ) where
  toFun ψ s := ∑ b, A (s i) b * ψ (update s i b)
  map_add' ψ φ := by funext s; simp [mul_add, sum_add_distrib]
  map_smul' c ψ := by funext s; simp [Fin.sum_univ_two]; ring

/-- Spin component `S_i^a` at site `i`. -/
noncomputable def spinOp {N : ℕ} (i : Fin N) (a : Fin 3) : Module.End ℂ (Config N → ℂ) :=
  siteOp i (spinHalf a)

/-- Total spin component `S_tot^a = Σ_i S_i^a`. -/
noncomputable def totalSpin {N : ℕ} (a : Fin 3) : Module.End ℂ (Config N → ℂ) :=
  ∑ i, spinOp i a

/-- Total spin squared `S_tot² = Σ_a (S_tot^a)²`. -/
noncomputable def totalSpinSq {N : ℕ} : Module.End ℂ (Config N → ℂ) :=
  ∑ a, totalSpin a * totalSpin a

/-- Total lowering operator `S_tot⁻ = S_tot^x − i S_tot^y`. -/
noncomputable def totalLowering {N : ℕ} : Module.End ℂ (Config N → ℂ) :=
  totalSpin 0 - Complex.I • totalSpin 1

/-- The exchange coupling `S_i · S_j = Σ_a S_i^a S_j^a`. -/
noncomputable def heisenbergSpinDot {N : ℕ} (i j : Fin N) : Module.End ℂ (Config N → ℂ) :=
  ∑ a, spinOp i a * spinOp j a

/-- The site-exchange operator `(P_ij ψ)(s) = ψ(s ∘ (i j))`. -/
noncomputable def swapOp {N : ℕ} (i j : Fin N) : Module.End ℂ (Config N → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun s : Config N => s ∘ Equiv.swap i j

/-- The Heisenberg Hamiltonian `H = −J Σ_{(i,j) ∈ E} S_i · S_j` on the edge set `E`. -/
noncomputable def heisenberg {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N)) :
    Module.End ℂ (Config N → ℂ) :=
  -(J : ℂ) • ∑ e ∈ E, heisenbergSpinDot e.1 e.2

/-- The fully polarized state `|↑↑…↑⟩`. -/
noncomputable def polarized {N : ℕ} : Config N → ℂ := Pi.single (fun _ => 0) 1

/-- **Dirac exchange identity.** For distinct sites, `S_i · S_j = (2 P_ij − 1) / 4`. -/
theorem spinDot_eq_swap {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    heisenbergSpinDot i j = (1 / 4 : ℂ) • ((2 : ℂ) • swapOp i j - 1) := by
  sorry

/-- **SU(2) invariance.** `[H, S_tot^a] = 0` for each component `a = x, y, z`. -/
theorem heisenberg_commute_totalSpin {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (a : Fin 3) :
    Commute (heisenberg J E) (totalSpin a) := by
  sorry

/-- **Total-spin conservation.** `[H, S_tot²] = 0`. -/
theorem heisenberg_commute_totalSpinSq {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    Commute (heisenberg J E) totalSpinSq := by
  sorry

/-- **Polarized eigenstate.** `H |↑…↑⟩ = −(J |E| / 4) |↑…↑⟩`. -/
theorem heisenberg_polarized {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    heisenberg J E polarized = ((-(J * E.card / 4) : ℝ) : ℂ) • polarized := by
  sorry

/-- `S_tot^z |↑…↑⟩ = (N/2) |↑…↑⟩`: the polarized state has maximal `S_tot^z`. -/
theorem totalSpin_z_polarized {N : ℕ} :
    totalSpin 2 (polarized (N := N)) = ((N : ℂ) / 2) • polarized := by
  sorry

/-- **Ferromagnetic multiplet.** Every lowered state `(S_tot⁻)ᵏ |↑…↑⟩` satisfies the same
eigenvalue equation as `|↑…↑⟩`, with energy `−J |E| / 4`. -/
theorem heisenberg_lowering_pow_polarized {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (k : ℕ) :
    heisenberg J E ((totalLowering ^ k) polarized) =
      ((-(J * E.card / 4) : ℝ) : ℂ) • (totalLowering ^ k) polarized := by
  sorry

/-- **Ferromagnetic lower bound.** For `J ≥ 0`, `⟨ψ, H ψ⟩ ≥ −(J |E| / 4) ‖ψ‖²` for every state,
together with `heisenberg_polarized`, `−J |E| / 4` is the ground-state energy. -/
theorem heisenberg_expect_ge {N : ℕ} (J : ℝ) (E : Finset (Fin N × Fin N))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (hJ : 0 ≤ J) (ψ : Config N → ℂ) :
    -(J * E.card / 4) * ∑ s, ‖ψ s‖ ^ 2 ≤ (∑ s, star (ψ s) * heisenberg J E ψ s).re := by
  sorry

end Coelestis.CondensedMatter
