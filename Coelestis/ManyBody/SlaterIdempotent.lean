import QM.ManyBody.QuasiFree

/-!
# MB-07 · Single determinant iff idempotent one-particle density matrix (proof)

Proofs of the statements in `CoelestisStatements/ManyBody/SlaterIdempotent.lean`, under the same
names, on top of the vendored `lean_dft` second-quantization library (`QM.ManyBody`).

**Proof sketch.**

* (⇒) Wick's theorem for a creation string of orthonormal orbitals (`QM.ManyBody.wick_of_proj`
  with `orbProj_h1`, `orbProj_h2`) gives `γ_ab = (Σ_c φ_c φ_c†)_ba`. Writing the orbitals as the
  columns of an `M × N` matrix `A` with `A† A = 1`, the projector is `A A†`, so it is idempotent and
  `rank (A A†) = rank A = rank (A† A) = N`. A phase does not change `γ`.
* (⇐) Rotate to natural orbitals (`QM.ManyBody.natural_orbitals`): in the rotated frame `γ` is
  diagonal with occupations `n_k`, still idempotent, so `n_k ∈ {0, 1}`. Let `s` be the occupied set.
  The diagonal entry `n_k` is the total weight of configurations containing `k`
  (`QM.ManyBody.rdm1_diag_re`), so a configuration that contains an empty mode or misses a filled
  mode has zero amplitude: the rotated state is a phase times the single configuration `|s⟩`, and
  `|s| = N` by particle number. Rotating back gives a creation string of `N` orthonormal orbitals
  (columns of the inverse rotation).
-/

namespace Coelestis.ManyBody

open Matrix QM.ManyBody Finset
open scoped ComplexOrder

variable {M : ℕ}

/-- The orbitals as the columns of an `M × N` coefficient matrix. -/
private def orbMat {N : ℕ} (Φ : Fin N → Fin M → ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun x a => Φ a x

private lemma orbProj_eq_mul {N : ℕ} (Φ : Fin N → Fin M → ℂ) :
    orbProj Φ = orbMat Φ * (orbMat Φ)ᴴ := by
  ext x y
  simp [orbProj, orbMat, Matrix.mul_apply, conjTranspose_apply]

private lemma orbMat_gram {N : ℕ} {Φ : Fin N → Fin M → ℂ}
    (hOrth : ∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) :
    (orbMat Φ)ᴴ * orbMat Φ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, ← hOrth]
  simp [dotProduct, orbMat, conjTranspose_apply]

/-- `Σ_a φ_a φ_a†` is idempotent for orthonormal orbitals. -/
private lemma orbProj_idem {N : ℕ} {Φ : Fin N → Fin M → ℂ}
    (hOrth : ∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) :
    orbProj Φ * orbProj Φ = orbProj Φ := by
  rw [orbProj_eq_mul]
  calc orbMat Φ * (orbMat Φ)ᴴ * (orbMat Φ * (orbMat Φ)ᴴ)
      = orbMat Φ * ((orbMat Φ)ᴴ * orbMat Φ) * (orbMat Φ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [orbMat_gram hOrth, Matrix.mul_one]

/-- A phase does not change the one-particle density matrix. -/
private lemma rdm1_smul {c : ℂ} (hPhase : ‖c‖ = 1) (Ψ : Fock M) : rdm1 (c • Ψ) = rdm1 Ψ := by
  ext a b
  simp only [rdm1, map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, Complex.mul_conj', hPhase]
  simp

/-- The one-particle density matrix of a creation string of orthonormal orbitals. -/
private lemma rdm1_strV_apply {N : ℕ} {Φ : Fin N → Fin M → ℂ}
    (hOrth : ∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) (a b : Fin M) :
    rdm1 (WithLp.toLp 2 (strV Φ)) a b = orbProj Φ b a := by
  have h := wick_of_proj (orbProj_h1 (Φ := Φ)) (orbProj_h2 hOrth) ![a] ![b]
  rw [strV_norm hOrth, one_mul] at h
  simp only [creStr, annStr, mul_one, one_mul, det_unique, of_apply, Fin.default_eq_zero,
    Matrix.cons_val_fin_one] at h
  have h2 := inner_toFockCLM (cre a * ann b) (WithLp.toLp 2 (strV Φ))
  rw [rdm1, show creOp a (annOp b (WithLp.toLp 2 (strV Φ))) =
    toFockCLM (cre a * ann b) (WithLp.toLp 2 (strV Φ)) by rw [map_mul]; rfl, h2]
  exact h

theorem rdm1_idempotent_of_slater {M N : ℕ} {Ψ : Fock M} (Φ : Fin N → Fin M → ℂ)
    (hOrth : ∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0)
    (c : ℂ) (hPhase : ‖c‖ = 1) (hSlater : Ψ = c • WithLp.toLp 2 (strV Φ)) :
    IsNState N Ψ ∧ (rdm1 Ψ)ᵀ = orbProj Φ ∧ rdm1 Ψ * rdm1 Ψ = rdm1 Ψ ∧ (rdm1 Ψ).rank = N := by
  have hγ : rdm1 Ψ = (orbProj Φ)ᵀ := by
    rw [hSlater, rdm1_smul hPhase]
    ext a b
    exact rdm1_strV_apply hOrth a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · subst hSlater
    refine ⟨?_, ?_⟩
    · have hin : inner ℂ (WithLp.toLp 2 (strV Φ) : Fock M) (WithLp.toLp 2 (strV Φ)) = 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        exact strV_norm hOrth
      rw [inner_self_eq_norm_sq_to_K] at hin
      have h2 : ‖(WithLp.toLp 2 (strV Φ) : Fock M)‖ ^ 2 = 1 := by
        have h3 : ((‖(WithLp.toLp 2 (strV Φ) : Fock M)‖ ^ 2 : ℝ) : ℂ) = 1 := by
          push_cast; exact hin
        exact_mod_cast h3
      rw [norm_smul, hPhase, one_mul]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
    · rw [map_smul]
      unfold numTotOp
      rw [toEuclideanCLM_toLp, numTot_mulVec_strV, WithLp.toLp_smul, smul_comm]
  · rw [hγ, transpose_transpose]
  · rw [hγ, ← transpose_mul, orbProj_idem hOrth]
  · rw [hγ, rank_transpose, orbProj_eq_mul, rank_self_mul_conjTranspose,
      ← rank_conjTranspose_mul_self, orbMat_gram hOrth, rank_one, Fintype.card_fin]

/-- `U(1)` is the identity: it is a unitary idempotent. -/
private lemma modeRotOp_one : modeRotOp (1 : Matrix (Fin M) (Fin M) ℂ) = 1 := by
  have hU := modeRotOp_mem_unitary (one_mem (unitaryGroup (Fin M) ℂ))
  have hW : modeRotOp (1 : Matrix (Fin M) (Fin M) ℂ) * modeRotOp 1 = modeRotOp 1 := by
    rw [← modeRotOp_mul (one_mem _), Matrix.one_mul]
  calc modeRotOp (1 : Matrix (Fin M) (Fin M) ℂ)
      = star (modeRotOp 1) * modeRotOp 1 * modeRotOp 1 := by
        rw [Unitary.star_mul_self_of_mem hU, one_mul]
    _ = star (modeRotOp 1) * modeRotOp 1 := by rw [mul_assoc, hW]
    _ = 1 := Unitary.star_mul_self_of_mem hU

theorem slater_of_rdm1_idempotent {M N : ℕ} {Ψ : Fock M} (hΨ : IsNState N Ψ)
    (hIdem : rdm1 Ψ * rdm1 Ψ = rdm1 Ψ) :
    ∃ Φ : Fin N → Fin M → ℂ, (∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) ∧
      (rdm1 Ψ)ᵀ = orbProj Φ ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ Ψ = c • WithLp.toLp 2 (strV Φ) := by
  obtain ⟨u, hu, n, hdiag, -, -⟩ := natural_orbitals hΨ
  set Ψ' := modeRotOp u Ψ with hΨ'def
  have hN' : IsNState N Ψ' := hΨ.modeRotOp hu
  -- the rotated density matrix is still idempotent
  have huu : uᵀ * u.map star = 1 := by
    have h := (mem_unitaryGroup_iff').mp hu
    have := congrArg transpose h
    rwa [transpose_mul, transpose_one, star_eq_conjTranspose, conjTranspose, transpose_map,
      transpose_transpose] at this
  have hIdem' : rdm1 Ψ' * rdm1 Ψ' = rdm1 Ψ' := by
    rw [hΨ'def, rdm1_modeRotOp hu]
    calc u.map star * rdm1 Ψ * uᵀ * (u.map star * rdm1 Ψ * uᵀ)
        = u.map star * rdm1 Ψ * (uᵀ * u.map star) * rdm1 Ψ * uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [huu, Matrix.mul_one, Matrix.mul_assoc (u.map star), hIdem]
  -- so the natural occupations are `0` or `1`
  have hn01 : ∀ k, n k = 0 ∨ n k = 1 := by
    intro k
    have h := congrFun (congrFun hIdem' k) k
    rw [hdiag, diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h
    have h' : n k * n k = n k := by exact_mod_cast h
    rcases mul_eq_zero.mp (show n k * (n k - 1) = 0 by linear_combination h') with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  set s : Finset (Fin M) := univ.filter (fun k => n k = 1)
  -- occupations as weights of configurations
  have hw : ∀ k, n k = ∑ t, if k ∈ t then ‖Ψ' t‖ ^ 2 else 0 := by
    intro k
    rw [← rdm1_diag_re, hdiag, diagonal_apply_eq, Complex.ofReal_re]
  have htot : ∑ t, ‖Ψ' t‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hN'.1, one_pow]
  -- only the configuration `s` carries amplitude
  have hsupp : ∀ t, t ≠ s → Ψ' t = 0 := by
    intro t hts
    by_cases hsub : t ⊆ s
    · obtain ⟨k, hks, hkt⟩ := not_subset.mp fun h => hts (subset_antisymm hsub h)
      have hk1 : n k = 1 := (mem_filter.mp hks).2
      have hsplit : ∑ t', ‖Ψ' t'‖ ^ 2 = (∑ t', if k ∈ t' then ‖Ψ' t'‖ ^ 2 else 0) +
          ∑ t', if k ∈ t' then 0 else ‖Ψ' t'‖ ^ 2 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun t' _ => ?_
        split_ifs <;> simp
      rw [htot, ← hw, hk1] at hsplit
      have h0 : ∑ t', (if k ∈ t' then 0 else ‖Ψ' t'‖ ^ 2) = 0 := by linarith
      have := (sum_eq_zero_iff_of_nonneg (fun t' _ => by split_ifs <;> positivity)).mp h0 t
        (mem_univ _)
      simp only [hkt, ite_false] at this
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    · obtain ⟨k, hkt, hks⟩ := not_subset.mp hsub
      have hk0 : n k = 0 := (hn01 k).resolve_right fun h => hks (mem_filter.mpr ⟨mem_univ _, h⟩)
      have h0 := hw k
      rw [hk0] at h0
      have := (sum_eq_zero_iff_of_nonneg (fun t' _ => by split_ifs <;> positivity)).mp h0.symm t
        (mem_univ _)
      simp only [hkt, ite_true] at this
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hΨ'eq : Ψ' = Ψ' s • EuclideanSpace.single s 1 := by
    ext t
    by_cases h : t = s
    · subst h; simp
    · rw [hsupp t h]; simp [EuclideanSpace.single, h]
  have hc : ‖Ψ' s‖ = 1 := by
    have h := hN'.1
    rw [hΨ'eq, norm_smul] at h
    simpa using h
  have hcard : s.card = N := by
    by_contra h
    rw [isNState_apply_eq_zero hN' h, norm_zero] at hc
    exact zero_ne_one hc
  -- rotate back
  have hus : star u ∈ unitaryGroup (Fin M) ℂ := Unitary.star_mem hu
  have hback : modeRotOp (star u) Ψ' = Ψ := by
    rw [hΨ'def, ← _root_.mul_apply_eq_comp, ← modeRotOp_mul hus,
      (mem_unitaryGroup_iff').mp hu, modeRotOp_one, _root_.one_apply_eq_self]
  set Φ : Fin N → Fin M → ℂ := rotOrb (star u) s hcard with hΦ
  have hOrth : ∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0 := by
    intro a b
    rw [hΦ, rotOrb, rotOrb, col_overlap hus]
    simp [(s.orderEmbOfFin hcard).injective.eq_iff]
  have hslat : modeRotOp (star u) (EuclideanSpace.single s 1) = WithLp.toLp 2 (strV Φ) := by
    rw [modeRotOp, EuclideanSpace.single, PiLp.single, toEuclideanCLM_toLp,
      modeRot_mulVec_single _ s hcard]
  have hΨeq : Ψ = Ψ' s • WithLp.toLp 2 (strV Φ) := by
    rw [← hback, ← hslat, ← map_smul, ← hΨ'eq]
  exact ⟨Φ, hOrth, (rdm1_idempotent_of_slater Φ hOrth _ hc hΨeq).2.1, Ψ' s, hc, hΨeq⟩

theorem slater_iff_rdm1_idempotent {M N : ℕ} {Ψ : Fock M} (hΨ : IsNState N Ψ) :
    rdm1 Ψ * rdm1 Ψ = rdm1 Ψ ↔
      ∃ Φ : Fin N → Fin M → ℂ, (∀ a b, star (Φ a) ⬝ᵥ Φ b = if a = b then 1 else 0) ∧
        ∃ c : ℂ, ‖c‖ = 1 ∧ Ψ = c • WithLp.toLp 2 (strV Φ) := by
  constructor
  · intro hIdem
    obtain ⟨Φ, hOrth, -, c, hc, hEq⟩ := slater_of_rdm1_idempotent hΨ hIdem
    exact ⟨Φ, hOrth, c, hc, hEq⟩
  · rintro ⟨Φ, hOrth, c, hc, hEq⟩
    exact (rdm1_idempotent_of_slater Φ hOrth c hc hEq).2.2.1

end Coelestis.ManyBody
