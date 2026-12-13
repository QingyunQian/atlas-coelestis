import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# AM-11 · Jaynes–Cummings model: dressed-state spectrum and vacuum Rabi oscillations (statement)

**Theory.** A two-level atom (ground `g`, excited `e`, frequency `ω_a`) coupled to one cavity mode
(frequency `ω_c`) in the rotating-wave approximation has the Jaynes–Cummings Hamiltonian
`H = ω_c a†a + (ω_a / 2) σ_z + g (a σ₊ + a† σ₋)` (ħ = 1). It conserves the excitation number
`a†a + σ₊σ₋`, so `H` is block diagonal: the ground state `|g, 0⟩` is a 1×1 block and, for each
`n ≥ 0`, the pair `|e, n⟩`, `|g, n + 1⟩` spans an invariant 2×2 block
`H_n = [[n ω_c + ω_a / 2, g √(n + 1)], [g √(n + 1), (n + 1) ω_c − ω_a / 2]]`.
Diagonalizing a block gives the dressed energies
`E_± = (n + ½) ω_c ± ½ √(Δ² + 4 g² (n + 1))`, `Δ = ω_a − ω_c`: the block's mean energy shifted by
plus or minus half the photon-number-dependent Rabi frequency. On resonance (`Δ = 0`) an atom
prepared in `|e, n⟩` oscillates to `|g, n + 1⟩` with populations `cos²(g √(n + 1) t)` and
`sin²(g √(n + 1) t)`; for `n = 0` this is the vacuum Rabi oscillation `cos²(g t)`, `sin²(g t)`.

**Setting.** Finite-dimensional. Everything is stated on the explicit real symmetric 2×2 block
`jcBlock ωc ωa g n` with basis order `(|e, n⟩, |g, n + 1⟩)`; units ħ = 1; `ωc`, `ωa`, `g` are
arbitrary reals and `n` is a natural number. The spectrum is stated two ways: the characteristic
polynomial factors as `(E − E₊)(E − E₋)`, each `E_±` has a nonzero eigenvector, and every real
eigenvalue is `E₊` or `E₋`. The dynamics are stated for an arbitrary differentiable
`ψ : ℝ → ℂ²` solving the Schrödinger equation `ψ' = −i H_n ψ` on the block, with resonance
`ω_a = ω_c` and initial state `ψ(0) = |e, n⟩` as explicit hypotheses; the theorem fixes the
populations at every time `t`, so it includes uniqueness of the solution.

**Not covered here.** The decomposition of the full Jaynes–Cummings Hamiltonian into these blocks
(on a truncated or infinite Fock space) is described in words only; the 1×1 ground block; explicit
eigenvectors in closed form (their existence is proved); detuned dynamics (the two-level detuned
Rabi formula is AM-09, imported from AxQMLib); collapse and revival for coherent fields; cavity
or atomic losses; and the derivation of the rotating-wave approximation.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AMOPhysics/JaynesCummings.lean` under the same names.
-/

namespace Coelestis.AMOPhysics

open Matrix Complex

/-- The Jaynes–Cummings Hamiltonian (ħ = 1) restricted to the invariant block spanned by
`|e, n⟩` (index `0`) and `|g, n + 1⟩` (index `1`), for cavity frequency `ωc`, atomic frequency `ωa`
and vacuum coupling `g`: diagonal energies `n ω_c + ω_a / 2` and `(n + 1) ω_c − ω_a / 2`,
off-diagonal coupling `g √(n + 1)`. -/
noncomputable def jcBlock (ωc ωa g : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![n * ωc + ωa / 2, g * Real.sqrt (n + 1); g * Real.sqrt (n + 1), (n + 1) * ωc - ωa / 2]

/-- The dressed energy `(n + ½) ω_c + s · ½ √(Δ² + 4 g² (n + 1))` with detuning
`Δ = ω_a − ω_c`; `s = 1` gives `E₊` and `s = −1` gives `E₋`. -/
noncomputable def dressedEnergy (ωc ωa g : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (n + 1 / 2) * ωc + s * (1 / 2) * Real.sqrt ((ωa - ωc) ^ 2 + 4 * g ^ 2 * (n + 1))

/-- **Characteristic polynomial.** The characteristic polynomial of the block, evaluated at `E`,
factors as `(E − E₊)(E − E₋)`. -/
theorem jcBlock_charpoly_eval (ωc ωa g : ℝ) (n : ℕ) (E : ℝ) :
    (jcBlock ωc ωa g n).charpoly.eval E =
      (E - dressedEnergy ωc ωa g n 1) * (E - dressedEnergy ωc ωa g n (-1)) := by
  sorry

/-- **Dressed states.** For each sign `s = ±1` the dressed energy
`E_s = (n + ½) ω_c + s · ½ √(Δ² + 4 g² (n + 1))` is an eigenvalue of the block: it has a nonzero
eigenvector. -/
theorem jcBlock_hasEigenvector (ωc ωa g : ℝ) (n : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ jcBlock ωc ωa g n *ᵥ v = dressedEnergy ωc ωa g n s • v := by
  sorry

/-- **Completeness of the dressed spectrum.** Every eigenvalue of the block is one of the two
dressed energies `E₊` or `E₋`. -/
theorem jcBlock_eigenvalue_eq (ωc ωa g : ℝ) (n : ℕ) (E : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0)
    (hEig : jcBlock ωc ωa g n *ᵥ v = E • v) :
    E = dressedEnergy ωc ωa g n 1 ∨ E = dressedEnergy ωc ωa g n (-1) := by
  sorry

/-- **Resonant Rabi oscillation in the `n`-th block.** On resonance (`ω_a = ω_c`), every
solution of the Schrödinger equation `ψ' = −i H ψ` (ħ = 1) on the block that starts in `|e, n⟩`
has populations `|ψ_{e,n}(t)|² = cos²(g √(n + 1) t)` and `|ψ_{g,n+1}(t)|² = sin²(g √(n + 1) t)`. -/
theorem resonant_rabi (ωc ωa g : ℝ) (n : ℕ) (hRes : ωa = ωc) (ψ : ℝ → Fin 2 → ℂ)
    (hSchr : ∀ t, HasDerivAt ψ (-I • ((jcBlock ωc ωa g n).map Complex.ofReal *ᵥ ψ t)) t)
    (hInit : ψ 0 = ![1, 0]) (t : ℝ) :
    Complex.normSq (ψ t 0) = Real.cos (g * Real.sqrt (n + 1) * t) ^ 2 ∧
      Complex.normSq (ψ t 1) = Real.sin (g * Real.sqrt (n + 1) * t) ^ 2 := by
  sorry

/-- **Vacuum Rabi oscillation.** On resonance, an excited atom in the empty cavity (`|e, 0⟩`)
stays excited with probability `cos²(g t)` and has emitted a photon (`|g, 1⟩`) with probability
`sin²(g t)`. -/
theorem vacuum_rabi (ωc ωa g : ℝ) (hRes : ωa = ωc) (ψ : ℝ → Fin 2 → ℂ)
    (hSchr : ∀ t, HasDerivAt ψ (-I • ((jcBlock ωc ωa g 0).map Complex.ofReal *ᵥ ψ t)) t)
    (hInit : ψ 0 = ![1, 0]) (t : ℝ) :
    Complex.normSq (ψ t 0) = Real.cos (g * t) ^ 2 ∧
      Complex.normSq (ψ t 1) = Real.sin (g * t) ^ 2 := by
  sorry

end Coelestis.AMOPhysics
