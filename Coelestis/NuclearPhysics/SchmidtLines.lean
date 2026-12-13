import QM.AngularMomentum.CoupledBasis

/-!
# NP-08 · Schmidt lines: single-particle magnetic moments for `j = l ± ½` (proof)

Proofs of the statements in `CoelestisStatements/NuclearPhysics/SchmidtLines.lean`, under the same
names, with the same definitions. Catalogue id NP-08.

**Proof sketch.**
* `landeG_upper`, `landeG_lower`: substitute `j = l ± ½` into the Landé factor; `j(j + 1)` is
  nonzero (`j ≥ ½`), and the identities are rational-function arithmetic (`field_simp`, `ring`).
* `stretched_upper`, `stretched_lower`: lean_dft's `pairJp_hw`, `pairJz_hw` and
  `IsSU2.S2_ladder` at ladder step `0`, with `n₁ + n₂ = 2l + 1`.
* The stretched states are explicit: `hw (2l) 1 0 = e_0 ⊗ e_↑` and
  `hw (2l) 1 1 = e_0 ⊗ e_↓ − (1/2l) e_1 ⊗ e_↑`. With `‖e_0‖² = 1`, `‖e_1‖² = 2l` and
  `‖e_↑‖² = ‖e_↓‖² = 1`, the norm of the second is `1 + 1/2l`, its squared weights are
  `1/(2l + 1)` and `2l/(2l + 1)`, and `μ_z` is diagonal with eigenvalue
  `g_l m_l + g_s m_s` on each product state. Each sum over `Fin (2l + 1) × Fin 2` reduces to its
  one or two nonzero terms (`Fintype.sum_eq_single`, `Fintype.sum_eq_add`); the rest is `field_simp`
  and `ring`.
* `schmidt_lines` combines the two forms.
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

/-- `μ_z` is diagonal: `g_l m_l + g_s m_s` on the product state `q`. -/
private lemma muZ_apply (gl gs : ℝ) (n : ℕ) (f : Fin (n + 1) × Fin 2 → ℝ)
    (q : Fin (n + 1) × Fin 2) :
    muZ gl gs n f q = (gl * ((n : ℝ) / 2 - q.1) + gs * (1 / 2 - q.2)) * f q := by
  simp only [muZ, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, onFst_apply, onSnd_apply, spinSz_apply]
  push_cast; ring

/-- `hw n 1 0 = e_0 ⊗ e_↑`. -/
private lemma hw_zero_apply (n : ℕ) (q : Fin (n + 1) × Fin 2) :
    hw (K := ℝ) n 1 0 q = if q = (0, 0) then 1 else 0 := by
  obtain ⟨x, y⟩ := q
  by_cases h : (x : ℕ) + y = 0
  · have hx : x = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    have hy : y = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst hx hy
    rw [hw_of_eq h]; simp [cgc]
  · have hne : ((x, y) : Fin (n + 1) × Fin 2) ≠ (0, 0) := by
      intro he
      simp only [Prod.mk.injEq] at he
      apply h; simp [he.1, he.2]
    rw [hw_of_ne (q := (x, y)) h]; simp [hne]

/-- In `hw n 1 0`, inner products reduce to the single state `(0, 0)`. -/
private lemma pairIp_hw_zero (n : ℕ) (g : Fin (n + 1) × Fin 2 → ℝ) :
    pairIp n 1 (hw (K := ℝ) n 1 0) g = g (0, 0) := by
  unfold pairIp
  rw [Fintype.sum_eq_single (0, 0) fun q hq => by simp [hw_zero_apply, hq]]
  simp [hw_zero_apply, spinN]

/-- The two components of `hw n 1 1`: `e_1 ⊗ e_↑` with coefficient `−1/n` and `e_0 ⊗ e_↓` with
coefficient `1`; all others vanish. -/
private lemma hw_one_values {n : ℕ} (hn : 1 ≤ n) :
    hw (K := ℝ) n 1 1 (⟨1, by omega⟩, 0) = -1 / n ∧ hw (K := ℝ) n 1 1 (0, 1) = 1 ∧
      ∀ q : Fin (n + 1) × Fin 2, q ≠ (⟨1, by omega⟩, 0) ∧ q ≠ (0, 1) →
        hw (K := ℝ) n 1 1 q = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hw_of_eq (by simp)]; simp [cgc]
  · rw [hw_of_eq (by simp)]; simp [cgc]
  · rintro ⟨x, y⟩ ⟨ha, hb⟩
    apply hw_of_ne
    intro h
    dsimp only at h
    rcases Nat.lt_or_ge (x : ℕ) 1 with hx | hx
    · apply hb
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;>
        simp only [Fin.val_zero, Fin.val_one] <;> omega
    · apply ha
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;>
        (try simp only [Fin.val_zero]) <;> omega

/-- In `hw n 1 1`, inner products reduce to the two product states `(1, ↑)` and `(0, ↓)`. -/
private lemma pairIp_hw_one {n : ℕ} (hn : 1 ≤ n) (g : Fin (n + 1) × Fin 2 → ℝ) :
    pairIp n 1 (hw (K := ℝ) n 1 1) g = -1 / n * g (⟨1, by omega⟩, 0) * n + g (0, 1) := by
  obtain ⟨h1, h2, h0⟩ := hw_one_values hn
  unfold pairIp
  rw [Fintype.sum_eq_add (⟨1, by omega⟩, 0) (0, 1) (by simp [Prod.ext_iff, Fin.ext_iff])
    fun q hq => by rw [h0 q hq]; ring, h1, h2]
  simp [spinN]

/-- **Schmidt line `j = l + ½` from the projection theorem.** `g_j j = (j − ½) g_l + g_s/2`, and
this equals `g_l l + g_s/2`. -/
theorem landeG_upper (gl gs : ℝ) (l : ℕ) :
    landeG gl gs l (l + 1 / 2) * (l + 1 / 2) = schmidtUpper gl gs (l + 1 / 2) ∧
      schmidtUpper gl gs (l + 1 / 2) = gl * l + gs / 2 := by
  have hl : (0 : ℝ) < l + 1 / 2 := by positivity
  unfold landeG schmidtUpper
  constructor
  · field_simp
    ring
  · ring

/-- **Schmidt line `j = l − ½` from the projection theorem.** For `l ≥ 1`,
`g_j j = j/(j + 1) · [(j + 3/2) g_l − g_s/2]`. -/
theorem landeG_lower (gl gs : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    landeG gl gs l (l - 1 / 2) * (l - 1 / 2) = schmidtLower gl gs (l - 1 / 2) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hj : 2 * (l : ℝ) - 1 ≠ 0 := by linarith
  have hj1 : 2 * (l : ℝ) + 1 ≠ 0 := by linarith
  unfold landeG schmidtLower
  rw [show (l : ℝ) - 1 / 2 = (2 * l - 1) / 2 by ring]
  field_simp
  ring

/-- The state `|l, l⟩|↑⟩` (lean_dft's `hw (2l) 1 0`) is the stretched state of `j = l + ½`:
`J₊` kills it, `J_z = j` and `J² = j(j + 1)`. -/
theorem stretched_upper (l : ℕ) :
    pairJp (2 * l) 1 (hw (K := ℝ) (2 * l) 1 0) = 0 ∧
      pairJz (2 * l) 1 (hw (K := ℝ) (2 * l) 1 0) =
        ((l : ℝ) + 1 / 2) • hw (K := ℝ) (2 * l) 1 0 ∧
      (isSU2_pair (K := ℝ) (2 * l) 1).S2 (hw (2 * l) 1 0) =
        (((l : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2 + 1)) • hw (K := ℝ) (2 * l) 1 0 := by
  have hJp := pairJp_hw (K := ℝ) (n₁ := 2 * l) (n₂ := 1) (Nat.zero_le _)
  have hJz : pairJz (2 * l) 1 (hw (K := ℝ) (2 * l) 1 0) =
      ((l : ℝ) + 1 / 2) • hw (K := ℝ) (2 * l) 1 0 := by
    rw [pairJz_hw]; congr 1; push_cast; ring
  refine ⟨hJp, hJz, ?_⟩
  simpa [IsSU2.ladder] using (isSU2_pair (K := ℝ) (2 * l) 1).S2_ladder hJp hJz 0

/-- For `l ≥ 1`, lean_dft's `hw (2l) 1 1` is the stretched state of `j = l − ½`: `J₊` kills it,
`J_z = j` and `J² = j(j + 1)`. -/
theorem stretched_lower {l : ℕ} (hl : 1 ≤ l) :
    hw (K := ℝ) (2 * l) 1 1 ≠ 0 ∧
      pairJp (2 * l) 1 (hw (K := ℝ) (2 * l) 1 1) = 0 ∧
      pairJz (2 * l) 1 (hw (K := ℝ) (2 * l) 1 1) =
        ((l : ℝ) - 1 / 2) • hw (K := ℝ) (2 * l) 1 1 ∧
      (isSU2_pair (K := ℝ) (2 * l) 1).S2 (hw (2 * l) 1 1) =
        (((l : ℝ) - 1 / 2) * ((l : ℝ) - 1 / 2 + 1)) • hw (K := ℝ) (2 * l) 1 1 := by
  have hp : 1 ≤ min (2 * l) 1 := le_min (by omega) le_rfl
  have hJp := pairJp_hw (K := ℝ) hp
  have hJz : pairJz (2 * l) 1 (hw (K := ℝ) (2 * l) 1 1) =
      ((l : ℝ) - 1 / 2) • hw (K := ℝ) (2 * l) 1 1 := by
    rw [pairJz_hw]; congr 1; push_cast; ring
  refine ⟨hw_ne_zero hp, hJp, hJz, ?_⟩
  simpa [IsSU2.ladder] using (isSU2_pair (K := ℝ) (2 * l) 1).S2_ladder hJp hJz 0

/-- **Clebsch–Gordan weights of the stretched `j = l − ½` state.** For `l ≥ 1` the component
`|l, l − 1⟩|↑⟩` has squared weight `1/(2l + 1)` and `|l, l⟩|↓⟩` has `2l/(2l + 1)`. -/
theorem cgWeight_lower {l : ℕ} (hl : 1 ≤ l) :
    cgWeight (2 * l) (hw (2 * l) 1 1) (⟨1, by omega⟩, 0) = 1 / (2 * l + 1) ∧
      cgWeight (2 * l) (hw (2 * l) 1 1) (0, 1) = 2 * l / (2 * l + 1) := by
  have hn : 1 ≤ 2 * l := by omega
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨h1, h2, -⟩ := hw_one_values hn
  unfold cgWeight
  rw [pairIp_hw_one hn, h1, h2]
  simp only [spinN, Finset.prod_range_succ, Finset.prod_range_zero, Fin.val_zero, Fin.val_one]
  push_cast
  have h2l : (2 * (l : ℝ)) ≠ 0 := by positivity
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **Schmidt line `j = l + ½` from the coupled state.** `⟨μ_z⟩` in `|l, l⟩|↑⟩` is
`(j − ½) g_l + g_s/2`. -/
theorem expectation_upper (gl gs : ℝ) (l : ℕ) :
    expectation (2 * l) (muZ gl gs (2 * l)) (hw (2 * l) 1 0) = schmidtUpper gl gs (l + 1 / 2) := by
  unfold expectation schmidtUpper
  rw [pairIp_hw_zero, pairIp_hw_zero, muZ_apply]
  simp only [hw_zero_apply, Fin.val_zero]
  push_cast
  ring

/-- **Weighted sum for `j = l − ½`.** `⟨μ_z⟩` in the stretched state is
`(1/(2l + 1))(g_l (l − 1) + g_s/2) + (2l/(2l + 1))(g_l l − g_s/2)`. -/
theorem expectation_lower_weighted (gl gs : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    expectation (2 * l) (muZ gl gs (2 * l)) (hw (2 * l) 1 1) =
      1 / (2 * l + 1) * (gl * (l - 1) + gs / 2) + 2 * l / (2 * l + 1) * (gl * l - gs / 2) := by
  have hn : 1 ≤ 2 * l := by omega
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨h1, h2, -⟩ := hw_one_values hn
  unfold expectation
  rw [pairIp_hw_one hn, pairIp_hw_one hn, muZ_apply, muZ_apply, h1, h2]
  simp only [Fin.val_zero, Fin.val_one]
  push_cast
  have h2l : (2 * (l : ℝ)) ≠ 0 := by positivity
  have h2l1 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- **Schmidt line `j = l − ½` from the coupled state.** `⟨μ_z⟩` in the stretched state is
`j/(j + 1) · [(j + 3/2) g_l − g_s/2]` with `j = l − ½`. -/
theorem expectation_lower (gl gs : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    expectation (2 * l) (muZ gl gs (2 * l)) (hw (2 * l) 1 1) = schmidtLower gl gs (l - 1 / 2) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [expectation_lower_weighted gl gs hl]
  have h2l1 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  unfold schmidtLower
  rw [show (l : ℝ) - 1 / 2 + 1 = (2 * l + 1) / 2 by ring]
  field_simp
  ring

/-- **Schmidt lines.** In both stretched states `⟨μ_z⟩` equals the projection-theorem value
`g_j j`. -/
theorem schmidt_lines (gl gs : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    expectation (2 * l) (muZ gl gs (2 * l)) (hw (2 * l) 1 0) =
        landeG gl gs l (l + 1 / 2) * (l + 1 / 2) ∧
      expectation (2 * l) (muZ gl gs (2 * l)) (hw (2 * l) 1 1) =
        landeG gl gs l (l - 1 / 2) * (l - 1 / 2) := by
  rw [expectation_upper, (landeG_upper gl gs l).1, expectation_lower gl gs hl,
    landeG_lower gl gs hl]
  exact ⟨rfl, rfl⟩

end Coelestis.NuclearPhysics
