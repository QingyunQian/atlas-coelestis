import QM.AngularMomentum.CoupledBasis

/-!
# NP-08 · Schmidt lines: single-particle magnetic moments for `j = l ± ½` (statement)

**Theory.** In the extreme single-particle shell model the magnetic moment of an odd nucleus is
that of its last nucleon, with orbital angular momentum `l`, spin `s = ½` and total angular
momentum `j = l ± ½`. Its moment operator, in nuclear magnetons `μ_N`, is
`μ_z = g_l L_z + g_s S_z`, and the magnetic moment is `μ = ⟨j, m = j| μ_z |j, m = j⟩` in the
stretched state. Schmidt's formulas are
* `j = l + ½`: `μ = (j − ½) g_l + g_s/2 = g_l l + g_s/2`;
* `j = l − ½` (`l ≥ 1`): `μ = j/(j + 1) · [(j + 3/2) g_l − g_s/2]`.

The file states this twice.
1. **Projection-theorem form.** The projection (Landé) theorem gives `μ = g_j j` with
   `g_j = [j(j + 1)(g_l + g_s) + (l(l + 1) − s(s + 1))(g_l − g_s)] / (2 j(j + 1))` and `s = ½`
   (`landeG`). The projection theorem itself is taken as input here; the theorems
   `landeG_upper` and `landeG_lower` prove that `g_j j` equals the two Schmidt formulas.
2. **Clebsch–Gordan form.** Independently of the projection theorem, the expectation value of
   `g_l L_z + g_s S_z` is computed in the explicit stretched coupled states of `l ⊗ ½`:
   * `j = l + ½, m = j`: `|l, l⟩|↑⟩`, weight `1`;
   * `j = l − ½, m = j`: `√(1/(2l + 1)) |l, l − 1⟩|↑⟩ − √(2l/(2l + 1)) |l, l⟩|↓⟩`, squared
     Clebsch–Gordan weights `1/(2l + 1)` and `2l/(2l + 1)`.
   Hence for `j = l − ½` the moment is the weighted sum
   `(1/(2l + 1))(g_l (l − 1) + g_s/2) + (2l/(2l + 1))(g_l l − g_s/2)`, and both expectation values
   equal the Schmidt formulas (`expectation_upper`, `expectation_lower_weighted`,
   `expectation_lower`), and so equal `g_j j` (`schmidt_lines`).

**Setting.** Real `g_l` and `g_s` (`g_l = 1`, `g_s ≈ 5.586` for a proton; `g_l = 0`,
`g_s ≈ −3.826` for a neutron), orbital angular momentum `l ∈ ℕ`. The space of `l ⊗ ½` is
lean_dft's pair model `Fin (2l + 1) × Fin 2 → ℝ` with `n = 2l`: index `x` of the first factor is
`m_l = l − x`, index `y` of the second is `m_s = ½ − y` (`y = 0` is `↑`). lean_dft uses the
unnormalised ladder basis `e_x = L₋ˣ e_0`; its inner product `pairIp` gives `e_x ⊗ e_y` the squared
norm `spinN (2l) x · spinN 1 y`, the one in which `J₊† = J₋`, so expectation values
`⟨f, A f⟩ / ⟨f, f⟩` and squared Clebsch–Gordan weights `|f_q|² ‖e_q‖² / ⟨f, f⟩` are computed with
it and do not depend on the scale of `f`. The stretched states are lean_dft's highest weights
`hw (2l) 1 p` (`p = 0`: `j = l + ½`, `p = 1`: `j = l − ½`); `stretched_upper` and
`stretched_lower` check that they are killed by `J₊` and have `J_z = j` and
`J² = j(j + 1)`. For `j = l − ½` the hypothesis `1 ≤ l` is explicit.

**Not covered here.** Configuration mixing (core polarisation), meson-exchange currents,
quenching of `g_s` in nuclei, deformation and collective contributions, the Wigner–Eckart
derivation of the projection theorem itself, and states with `m ≠ j`. The numerical `g_s` values
in the tests are free-nucleon inputs, not measured nuclear moments.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/NuclearPhysics/SchmidtLines.lean` under the same names.
-/

namespace Coelestis.NuclearPhysics

open Module QM.AngularMomentum

/-- The Landé factor of the projection theorem for a spin-½ particle,
`g_j = [j(j + 1)(g_l + g_s) + (l(l + 1) − ¾)(g_l − g_s)] / (2 j(j + 1))`. -/
noncomputable def landeG (gl gs l j : ℝ) : ℝ :=
  (j * (j + 1) * (gl + gs) + (l * (l + 1) - 1 / 2 * (1 / 2 + 1)) * (gl - gs)) /
    (2 * j * (j + 1))

/-- The Schmidt moment for `j = l + ½`: `(j − ½) g_l + g_s/2`. -/
noncomputable def schmidtUpper (gl gs j : ℝ) : ℝ := (j - 1 / 2) * gl + gs / 2

/-- The Schmidt moment for `j = l − ½`: `j/(j + 1) · [(j + 3/2) g_l − g_s/2]`. -/
noncomputable def schmidtLower (gl gs j : ℝ) : ℝ := j / (j + 1) * ((j + 3 / 2) * gl - gs / 2)

/-- The magnetic-moment operator `μ_z = g_l L_z + g_s S_z` on `l ⊗ ½` (with `n = 2l`). -/
noncomputable def muZ (gl gs : ℝ) (n : ℕ) : End ℝ (Fin (n + 1) × Fin 2 → ℝ) :=
  gl • onFst (spinSz n) + gs • onSnd (spinSz 1)

/-- The expectation value `⟨f, A f⟩ / ⟨f, f⟩` in lean_dft's inner product on `l ⊗ ½`. -/
noncomputable def expectation (n : ℕ) (A : End ℝ (Fin (n + 1) × Fin 2 → ℝ))
    (f : Fin (n + 1) × Fin 2 → ℝ) : ℝ :=
  pairIp n 1 f (A f) / pairIp n 1 f f

/-- The squared Clebsch–Gordan weight `|f_q|² ‖e_q‖² / ⟨f, f⟩` of the product state `q` in `f`. -/
noncomputable def cgWeight (n : ℕ) (f : Fin (n + 1) × Fin 2 → ℝ) (q : Fin (n + 1) × Fin 2) : ℝ :=
  f q ^ 2 * (spinN n q.1 * spinN 1 q.2) / pairIp n 1 f f

/-- **Schmidt line `j = l + ½` from the projection theorem.** `g_j j = (j − ½) g_l + g_s/2`, and
this equals `g_l l + g_s/2`. -/
theorem landeG_upper (gl gs : ℝ) (l : ℕ) :
    landeG gl gs l (l + 1 / 2) * (l + 1 / 2) = schmidtUpper gl gs (l + 1 / 2) ∧
      schmidtUpper gl gs (l + 1 / 2) = gl * l + gs / 2 := by
  sorry

/-- **Schmidt line `j = l − ½` from the projection theorem.** For `l ≥ 1`,
`g_j j = j/(j + 1) · [(j + 3/2) g_l − g_s/2]`. -/
theorem landeG_lower (gl gs : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    landeG gl gs l (l - 1 / 2) * (l - 1 / 2) = schmidtLower gl gs (l - 1 / 2) := by
  sorry

/-- The state `|l, l⟩|↑⟩` (lean_dft's `hw (2l) 1 0`) is the stretched state of `j = l + ½`:
`J₊` kills it, `J_z = j` and `J² = j(j + 1)`. -/
theorem stretched_upper (l : ℕ) :
    pairJp (2 * l) 1 (hw (K := ℝ) (2 * l) 1 0) = 0 ∧
      pairJz (2 * l) 1 (hw (K := ℝ) (2 * l) 1 0) =
        ((l : ℝ) + 1 / 2) • hw (K := ℝ) (2 * l) 1 0 ∧
      (isSU2_pair (K := ℝ) (2 * l) 1).S2 (hw (2 * l) 1 0) =
        (((l : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2 + 1)) • hw (K := ℝ) (2 * l) 1 0 := by
  sorry

/-- For `l ≥ 1`, lean_dft's `hw (2l) 1 1` is the stretched state of `j = l − ½`: `J₊` kills it,
`J_z = j` and `J² = j(j + 1)`. -/
theorem stretched_lower {l : ℕ} (hl : 1 ≤ l) :
    hw (K := ℝ) (2 * l) 1 1 ≠ 0 ∧
      pairJp (2 * l) 1 (hw (K := ℝ) (2 * l) 1 1) = 0 ∧
      pairJz (2 * l) 1 (hw (K := ℝ) (2 * l) 1 1) =
        ((l : ℝ) - 1 / 2) • hw (K := ℝ) (2 * l) 1 1 ∧
      (isSU2_pair (K := ℝ) (2 * l) 1).S2 (hw (2 * l) 1 1) =
        (((l : ℝ) - 1 / 2) * ((l : ℝ) - 1 / 2 + 1)) • hw (K := ℝ) (2 * l) 1 1 := by
  sorry

/-- **Clebsch–Gordan weights of the stretched `j = l − ½` state.** For `l ≥ 1` the component
`|l, l − 1⟩|↑⟩` has squared weight `1/(2l + 1)` and `|l, l⟩|↓⟩` has `2l/(2l + 1)`. -/
theorem cgWeight_lower {l : ℕ} (hl : 1 ≤ l) :
    cgWeight (2 * l) (hw (2 * l) 1 1) (⟨1, by omega⟩, 0) = 1 / (2 * l + 1) ∧
      cgWeight (2 * l) (hw (2 * l) 1 1) (0, 1) = 2 * l / (2 * l + 1) := by
  sorry

/-- **Schmidt line `j = l + ½` from the coupled state.** `⟨μ_z⟩` in `|l, l⟩|↑⟩` is
`(j − ½) g_l + g_s/2`. -/
theorem expectation_upper (gl gs : ℝ) (l : ℕ) :
    expectation (2 * l) (muZ gl gs (2 * l)) (hw (2 * l) 1 0) = schmidtUpper gl gs (l + 1 / 2) := by
  sorry

/-- **Weighted sum for `j = l − ½`.** `⟨μ_z⟩` in the stretched state is
`(1/(2l + 1))(g_l (l − 1) + g_s/2) + (2l/(2l + 1))(g_l l − g_s/2)`. -/
theorem expectation_lower_weighted (gl gs : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    expectation (2 * l) (muZ gl gs (2 * l)) (hw (2 * l) 1 1) =
      1 / (2 * l + 1) * (gl * (l - 1) + gs / 2) + 2 * l / (2 * l + 1) * (gl * l - gs / 2) := by
  sorry

/-- **Schmidt line `j = l − ½` from the coupled state.** `⟨μ_z⟩` in the stretched state is
`j/(j + 1) · [(j + 3/2) g_l − g_s/2]` with `j = l − ½`. -/
theorem expectation_lower (gl gs : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    expectation (2 * l) (muZ gl gs (2 * l)) (hw (2 * l) 1 1) = schmidtLower gl gs (l - 1 / 2) := by
  sorry

/-- **Schmidt lines.** In both stretched states `⟨μ_z⟩` equals the projection-theorem value
`g_j j`. -/
theorem schmidt_lines (gl gs : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    expectation (2 * l) (muZ gl gs (2 * l)) (hw (2 * l) 1 0) =
        landeG gl gs l (l + 1 / 2) * (l + 1 / 2) ∧
      expectation (2 * l) (muZ gl gs (2 * l)) (hw (2 * l) 1 1) =
        landeG gl gs l (l - 1 / 2) * (l - 1 / 2) := by
  sorry

end Coelestis.NuclearPhysics
