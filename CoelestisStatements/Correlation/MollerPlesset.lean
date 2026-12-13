import CoelestisStatements.QuantumFoundations.WignerTwoNPlusOne

/-!
# CR-04 · Møller–Plesset perturbation theory (statement)

**Theory.** Møller and Plesset (1934) split the electronic Hamiltonian as `H = F + W`, where the
unperturbed operator `F = Σ_p ε_p a†_p a_p` is the sum of Fock operators in the canonical Hartree–Fock
spin-orbitals and `W = H − F` is the fluctuation potential. Each Slater determinant `Φ_s` built from
those orbitals is an eigenstate of `F` with eigenvalue `Σ_{p ∈ s} ε_p`; the Hartree–Fock determinant
`Φ₀` (occupied set `occ`) is the reference. Rayleigh–Schrödinger perturbation theory in `W` gives:

1. **MP1 = HF.** `E⁽⁰⁾ + E⁽¹⁾ = ⟨Φ₀|H|Φ₀⟩ = E_HF`, with `E⁽⁰⁾ = Σ_{i ∈ occ} ε_i`.
2. **MP2.** For a nondegenerate reference, `E⁽²⁾ = −Σ_{n≠0} |⟨Φ_n|W|Φ₀⟩|² / (E_n⁽⁰⁾ − E⁽⁰⁾)`.
   It is `≤ 0` for a ground-state reference, and `< 0` for a strict ground state coupled by `W`
   to another configuration. At a degeneracy, the formal sum uses Lean's division-by-zero
   convention and is not the physical nondegenerate MP2 formula.
3. **Brillouin.** If `⟨Φ_i^a|H|Φ₀⟩ = 0` for single excitations (Brillouin's theorem) and `H`
   couples `Φ₀` to nothing beyond double excitations (Slater–Condon rules for a two-body `H`),
   only doubles contribute to `E⁽²⁾`.
4. **Spin-orbital formula.**
   `E⁽²⁾ = ¼ Σ_{i,j ∈ occ} Σ_{a,b ∉ occ} |⟨ij||ab⟩|² / (ε_i + ε_j − ε_a − ε_b)`.

**Setting (which version).** Finite basis, in the determinant basis, reusing the all-order
Rayleigh–Schrödinger equations `RSEquations` of QM-08 (`Coelestis.QuantumFoundations`) and fqchem's
`Nondegenerate` (QM-06). Items 1–3 are stated for an arbitrary finite configuration index `ι`:
`H₀ = diagonal e` (the Fock operator is diagonal in the determinant basis), `W` a complex matrix,
reference configuration `g`. Item 3 takes an excitation-rank function `exc : ι → ℕ`
(`exc n = 0 ↔ n = g`) and Brillouin's theorem and the two-body truncation as hypotheses on the
matrix elements of `H = H₀ + W`.

For item 4 the configurations are the `N`-electron determinants of a finite set `σ` of
spin-orbitals, `Determinant σ N = {s : Finset σ // s.card = N}` (occupied sets), with orbital
energies `ε : σ → ℝ`, `E⁽⁰⁾_s = Σ_{p ∈ s} ε_p` (`detEnergy`) and excitation rank `|s \ occ|`.
The antisymmetrized integrals `⟨ij||ab⟩` are an input `A : σ → σ → σ → σ → ℂ`, antisymmetric in
`(i, j)` and in `(a, b)`, and the Slater–Condon rule for doubles is a hypothesis:
`|⟨Φ_{ij}^{ab}|W|Φ₀⟩| = |⟨ij||ab⟩|` whenever `occ \ s = {i, j}` and `s \ occ = {a, b}`.
The aufbau condition `ε_i < ε_a` (occupied below virtual) makes `Φ₀` the non-degenerate ground state
of `F` in the `N`-electron space (`detEnergy_lt_of_aufbau`).

**Not derived here (inputs as hypotheses).** The second-quantized Hamiltonian and the derivation of
Slater–Condon matrix elements, of `⟨ij||ab⟩` from one- and two-electron integrals, and of Brillouin's
theorem from the Hartree–Fock equations (MF-02, MF-04; the lean_dft Fock space of CR-01 is not used);
the Hartree–Fock determinant itself enters only through these hypotheses.

**Not covered.** Third and higher orders (MP3, MP4, …), convergence or divergence of the MP series,
size consistency / extensivity of MPn (linked-cluster theorem, CR-07), non-canonical orbitals,
open-shell and restricted variants, and spin adaptation. The Hylleraas variational form of `E⁽²⁾` is
CR-05.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Correlation/MollerPlesset.lean` under the same names. Catalogue id
CR-04 (propositions CR-04.1–CR-04.9).
-/

namespace Coelestis.Correlation

open Matrix FQChem.StatePrep.PerturbationTheory Coelestis.QuantumFoundations

/-- The Møller–Plesset Hamiltonian `H = H₀ + W` in the configuration basis, with
`H₀ = diagonal e` (the Fock operator `Σ_p ε_p a†_p a_p`, diagonal on determinants). -/
noncomputable def mpHamiltonian {ι : Type*} [DecidableEq ι] (e : ι → ℝ) (W : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (e i : ℂ)) + W

/-- The MP2 energy in sum-over-states form,
`−Σ_{n ≠ g} |⟨n|W|g⟩|² / (E_n⁽⁰⁾ − E_g⁽⁰⁾)`. -/
noncomputable def mp2Energy {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (W : Matrix ι ι ℂ) (g : ι) : ℝ :=
  -∑ n ∈ Finset.univ.erase g, Complex.normSq (W n g) / (e n - e g)

/-- **CR-04.1 · MP1 = HF.** For any solution of the Rayleigh–Schrödinger equations for
`H₀ + W` about the reference `g`, the zeroth- plus first-order energy is the expectation value of
the full Hamiltonian in the reference determinant: `E⁽⁰⁾ + E⁽¹⁾ = ⟨Φ₀|H|Φ₀⟩`. -/
theorem mp_zeroth_plus_first {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (W : Matrix ι ι ℂ) (g : ι) (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (hRS : RSEquations e W g ψ E) :
    E 0 + E 1 = star (ψ 0) ⬝ᵥ (mpHamiltonian e W *ᵥ ψ 0) := by
  sorry

/-- **CR-04.2 · Second-order energy.** For a non-degenerate reference and Hermitian `W`, the
second-order Rayleigh–Schrödinger energy is the MP2 energy
`E⁽²⁾ = −Σ_{n ≠ g} |W_ng|² / (e_n − e_g)`. -/
theorem mp_second_order {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (W : Matrix ι ι ℂ) (g : ι) (hnd : Nondegenerate e g) (hW : W.IsHermitian)
    (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (hRS : RSEquations e W g ψ E) :
    E 2 = (mp2Energy e W g : ℂ) := by
  sorry

/-- **CR-04.3 · Sign of the formal second-order sum.** If the reference is a ground state of `H₀`
(`e_g ≤ e_n` for all `n`), the totalized sum is nonpositive; its physical MP2 interpretation requires nondegeneracy. -/
theorem mp2Energy_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (W : Matrix ι ι ℂ) (g : ι) (hground : ∀ n, e g ≤ e n) :
    mp2Energy e W g ≤ 0 := by
  sorry

/-- **CR-04.4 · Strictly negative MP2 energy.** If the reference is the strict ground state of
`H₀` and `W` couples it to some other configuration, then `E⁽²⁾ < 0`. -/
theorem mp2Energy_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (W : Matrix ι ι ℂ) (g : ι) (hground : ∀ n, n ≠ g → e g < e n)
    (hcouple : ∃ n, n ≠ g ∧ W n g ≠ 0) :
    mp2Energy e W g < 0 := by
  sorry

/-- **CR-04.5 · Only double excitations contribute (Brillouin).** With an excitation rank
`exc` (`exc n = 0` exactly at the reference), Brillouin's theorem `⟨Φ_n|H|Φ₀⟩ = 0` for single
excitations and the two-body rule `⟨Φ_n|H|Φ₀⟩ = 0` beyond doubles, the MP2 sum runs over doubles
only. -/
theorem mp2Energy_doubles {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (W : Matrix ι ι ℂ) (g : ι) (exc : ι → ℕ) (hexc : ∀ n, exc n = 0 ↔ n = g)
    (hBrillouin : ∀ n, exc n = 1 → mpHamiltonian e W n g = 0)
    (hTwoBody : ∀ n, 2 < exc n → mpHamiltonian e W n g = 0) :
    mp2Energy e W g =
      -∑ n ∈ Finset.univ.filter (fun n => exc n = 2), Complex.normSq (W n g) / (e n - e g) := by
  sorry

/-- `N`-electron Slater determinants over the spin-orbitals `σ`, labelled by their occupied sets. -/
abbrev Determinant (σ : Type*) [Fintype σ] [DecidableEq σ] (N : ℕ) :=
  {s : Finset σ // s.card = N}

/-- Excitation rank of `s` relative to the reference `g`: the number of spin-orbitals occupied in
`s` but not in `g`. -/
def excitationRank {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} (g s : Determinant σ N) : ℕ :=
  (s.val \ g.val).card

/-- Zeroth-order energy of a determinant: the eigenvalue `Σ_{p ∈ s} ε_p` of the Fock operator
`Σ_p ε_p a†_p a_p`. -/
def detEnergy {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} (ε : σ → ℝ)
    (s : Determinant σ N) : ℝ :=
  ∑ p ∈ s.val, ε p

/-- **CR-04.6 · Energy denominator of a double excitation.** If `s` is the double excitation
`ij → ab` of `g` (`occ \ s = {i, j}`, `s \ occ = {a, b}`), then
`E_s⁽⁰⁾ − E⁽⁰⁾ = ε_a + ε_b − ε_i − ε_j`. -/
theorem detEnergy_double {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} (ε : σ → ℝ)
    (g s : Determinant σ N) (i j a b : σ) (hij : i ≠ j) (hab : a ≠ b)
    (hocc : g.val \ s.val = {i, j}) (hvirt : s.val \ g.val = {a, b}) :
    detEnergy ε s - detEnergy ε g = ε a + ε b - ε i - ε j := by
  sorry

/-- **CR-04.7 · Aufbau reference is the non-degenerate ground state of `F`.** If every occupied
orbital energy lies below every virtual one, every other `N`-electron determinant has strictly
higher zeroth-order energy. -/
theorem detEnergy_lt_of_aufbau {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} (ε : σ → ℝ)
    (g : Determinant σ N) (haufbau : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a)
    (s : Determinant σ N) (hs : s ≠ g) :
    detEnergy ε g < detEnergy ε s := by
  sorry

/-- **CR-04.8 · Spin-orbital MP2 formula.** Under Brillouin's theorem, the two-body truncation and
the Slater–Condon rule `|⟨Φ_{ij}^{ab}|W|Φ₀⟩| = |⟨ij||ab⟩|` for antisymmetric integrals `A`,
`E⁽²⁾ = ¼ Σ_{i,j ∈ occ} Σ_{a,b ∉ occ} |⟨ij||ab⟩|² / (ε_i + ε_j − ε_a − ε_b)`. -/
theorem mp2_spinOrbital {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} (ε : σ → ℝ)
    (W : Matrix (Determinant σ N) (Determinant σ N) ℂ) (g : Determinant σ N)
    (A : σ → σ → σ → σ → ℂ)
    (hAocc : ∀ i j a b, A j i a b = -A i j a b) (hAvirt : ∀ i j a b, A i j b a = -A i j a b)
    (hBrillouin : ∀ s, excitationRank g s = 1 → mpHamiltonian (detEnergy ε) W s g = 0)
    (hTwoBody : ∀ s, 2 < excitationRank g s → mpHamiltonian (detEnergy ε) W s g = 0)
    (hDoubles : ∀ (s : Determinant σ N) (i j a b : σ), i ≠ j → a ≠ b →
      g.val \ s.val = {i, j} → s.val \ g.val = {a, b} →
      Complex.normSq (W s g) = Complex.normSq (A i j a b)) :
    mp2Energy (detEnergy ε) W g =
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (A i j a b) / (ε i + ε j - ε a - ε b) := by
  sorry

/-- **CR-04.9 · Møller–Plesset through second order.** For an aufbau reference determinant,
Hermitian fluctuation potential `W`, and any solution of the Rayleigh–Schrödinger equations for
`F + W`: `E⁽⁰⁾ = Σ_{i ∈ occ} ε_i`, `E⁽⁰⁾ + E⁽¹⁾ = ⟨Φ₀|H|Φ₀⟩`, `E⁽²⁾` is the spin-orbital MP2 formula,
and it is `≤ 0`. -/
theorem moller_plesset {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} (ε : σ → ℝ)
    (W : Matrix (Determinant σ N) (Determinant σ N) ℂ) (g : Determinant σ N)
    (haufbau : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a) (hW : W.IsHermitian)
    (A : σ → σ → σ → σ → ℂ)
    (hAocc : ∀ i j a b, A j i a b = -A i j a b) (hAvirt : ∀ i j a b, A i j b a = -A i j a b)
    (hBrillouin : ∀ s, excitationRank g s = 1 → mpHamiltonian (detEnergy ε) W s g = 0)
    (hTwoBody : ∀ s, 2 < excitationRank g s → mpHamiltonian (detEnergy ε) W s g = 0)
    (hDoubles : ∀ (s : Determinant σ N) (i j a b : σ), i ≠ j → a ≠ b →
      g.val \ s.val = {i, j} → s.val \ g.val = {a, b} →
      Complex.normSq (W s g) = Complex.normSq (A i j a b))
    (ψ : ℕ → Determinant σ N → ℂ) (E : ℕ → ℂ) (hRS : RSEquations (detEnergy ε) W g ψ E) :
    E 0 = ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
      E 0 + E 1 = star (ψ 0) ⬝ᵥ (mpHamiltonian (detEnergy ε) W *ᵥ ψ 0) ∧
      E 2 = (((1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (A i j a b) / (ε i + ε j - ε a - ε b) : ℝ) : ℂ) ∧
      (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
        Complex.normSq (A i j a b) / (ε i + ε j - ε a - ε b) ≤ 0 := by
  sorry

end Coelestis.Correlation
