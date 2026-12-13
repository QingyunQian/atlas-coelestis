import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# PS-08 · Rouse model: normal modes and relaxation times (proof)

Proofs of the statements in `CoelestisStatements/SoftMatter/RouseModel.lean`, under the same names;
see that file for the theory, the setting and what is not covered.

Proof sketch:
1. Mathlib's `lapMatrix_mulVec_apply'` writes `(L x)ᵢ = ∑_{j ~ i} (xᵢ - xⱼ)`; on the path graph the
   neighbours of `i` are `i - 1` (if `i > 0`) and `i + 1` (if `i + 1 < N`).
2. With `θ = pπ/N` and `f(m) = cos(θ(m + 1/2))` for real `m`, the sum-to-product identity gives
   `2f(m) - f(m-1) - f(m+1) = (2 - 2cos θ) f(m) = 4 sin²(θ/2) f(m)` for every `m`. The free ends
   act as mirrors: `f(-1) = f(0)` (cos is even) and `f(N) = f(N-1)` (`sin(pπ) = 0`), so the end
   rows `f(0) - f(1)` and `f(N-1) - f(N-2)` obey the same identity.
3. `L` is symmetric, so `λ_p (v_p · v_q) = (L v_p) · v_q = v_p · (L v_q) = λ_q (v_p · v_q)`; the
   `λ_p` are distinct because `sin` is strictly increasing on `[0, π/2]`. Hence the modes are
   orthogonal; `v_p(0) = cos(pπ/(2N)) > 0`, so they are nonzero, linearly independent, and `N` of
   them span `ℝ^N`. Any eigenvector `w` with eigenvalue `μ ∉ {λ_p}` would be orthogonal to every
   `v_p`, hence to itself, so `w = 0`; this gives the spectrum.
4. `X_p = v_p · R` has derivative `v_p · (-(k/ζ) L R) = -(k/ζ) (L v_p) · R = -(k λ_p/ζ) X_p`;
   `exp(k λ_p t/ζ) X_p(t)` has zero derivative, hence is constant.
5. Jordan's inequality `2x/π ≤ sin x ≤ x` on `[0, π/2]` gives the bounds, and `sin x / x → 1`
   gives `N sin(pπ/(2N)) → pπ/2`.

Catalogue id PS-08 (propositions PS-08.1–PS-08.16).
-/

namespace Coelestis.SoftMatter

open Real Matrix Filter Topology

/-- The **Rouse matrix** of a chain of `N` beads (indices `0, …, N-1`) joined by nearest-neighbour
springs with free ends: the graph Laplacian `D - A` of Mathlib's path graph `pathGraph N`
(`SimpleGraph.lapMatrix`). Its diagonal is `1, 2, …, 2, 1` (all `0` for `N = 1`) and the entries
next to the diagonal are `-1`; see `rouseMatrix_apply`. -/
noncomputable def rouseMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (SimpleGraph.pathGraph N).lapMatrix ℝ

/-- The `p`-th **Rouse mode**: `v_p(n) = cos(p π (n + 1/2) / N)` for bead `n = 0, …, N-1`. -/
noncomputable def rouseMode (N p : ℕ) : Fin N → ℝ :=
  fun n => Real.cos (p * π * ((n : ℝ) + 1 / 2) / N)

/-- The `p`-th Rouse eigenvalue `λ_p = 4 sin²(p π / (2N))` (in units of the spring constant). -/
noncomputable def rouseEigenvalue (N p : ℕ) : ℝ := 4 * Real.sin (p * π / (2 * N)) ^ 2

private lemma rouseMatrix_mulVec_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    (rouseMatrix N *ᵥ x) i =
      (∑ j : Fin N, if (j : ℕ) + 1 = i then x i - x j else 0) +
      ∑ j : Fin N, if (i : ℕ) + 1 = j then x i - x j else 0 := by
  rw [rouseMatrix, SimpleGraph.lapMatrix_mulVec_apply', ← Finset.sum_add_distrib,
    SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : (j : ℕ) + 1 = i <;> by_cases h2 : (i : ℕ) + 1 = j <;>
    simp [SimpleGraph.pathGraph_adj, h1, h2]; omega

private lemma rouseMatrix_mulVec_nat {N : ℕ} (f : ℕ → ℝ) (i : Fin N) :
    (rouseMatrix N *ᵥ fun j => f j) i =
      (if (i : ℕ) = 0 then 0 else f i - f (i - 1)) +
      (if (i : ℕ) + 1 < N then f i - f (i + 1) else 0) := by
  rw [rouseMatrix_mulVec_apply]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun j => if j + 1 = (i : ℕ) then f i - f j else 0) N]
    obtain ⟨n, hn⟩ := i
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range]
      simp [show m < N by omega]
  · rw [Fin.sum_univ_eq_sum_range (fun j => if (i : ℕ) + 1 = j then f i - f j else 0) N,
      Finset.sum_ite_eq]
    simp

/-- **Entries of the Rouse matrix.** The diagonal entry of bead `i` is its number of springs
(`1` at a free end, `2` inside the chain), the entry for two neighbouring beads is `-1`, and all other
entries are `0`. -/
theorem rouseMatrix_apply {N : ℕ} (i j : Fin N) :
    rouseMatrix N i j =
      if i = j then (if (i : ℕ) = 0 then 0 else 1) + (if (i : ℕ) + 1 = N then 0 else 1)
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  have h : rouseMatrix N i j =
      (rouseMatrix N *ᵥ fun n : Fin N => (fun m : ℕ => if m = (j : ℕ) then (1 : ℝ) else 0) n) i := by
    simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Fin.val_inj, hb]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h, rouseMatrix_mulVec_nat (fun m : ℕ => if m = (j : ℕ) then (1 : ℝ) else 0) i]
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [Fin.mk.injEq]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- `4 sin²(θ/2) = 2 - 2 cos θ`. -/
private lemma four_sin_sq_half (θ : ℝ) : 4 * Real.sin (θ / 2) ^ 2 = 2 - 2 * Real.cos θ := by
  have h : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
  rw [h, Real.cos_two_mul]
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  linarith

/-- **Rouse modes are eigenvectors.** For every `p` (in particular `p = 0, …, N-1`),
`L v_p = 4 sin²(p π / (2N)) v_p`, where `v_p(n) = cos(p π (n + 1/2)/N)`, `n = 0, …, N-1`. -/
theorem rouseMatrix_mulVec_rouseMode (N p : ℕ) :
    rouseMatrix N *ᵥ rouseMode N p = rouseEigenvalue N p • rouseMode N p := by
  set θ : ℝ := p * π / N with hθ
  set f : ℝ → ℝ := fun m => Real.cos (θ * (m + 1 / 2)) with hf
  have hmode : rouseMode N p = fun j : Fin N => f ((j : ℕ) : ℝ) := by
    funext j; simp only [rouseMode, hf, hθ]; congr 1; ring
  have heig : rouseEigenvalue N p = 2 - 2 * Real.cos θ := by
    rw [rouseEigenvalue, ← four_sin_sq_half]; congr 3; rw [hθ]; ring
  have hint : ∀ m : ℝ, 2 * f m - f (m - 1) - f (m + 1) = (2 - 2 * Real.cos θ) * f m := by
    intro m
    simp only [hf]
    rw [show θ * (m - 1 + 1 / 2) = θ * (m + 1 / 2) - θ by ring,
      show θ * (m + 1 + 1 / 2) = θ * (m + 1 / 2) + θ by ring, Real.cos_sub, Real.cos_add]
    ring
  have hleft : f (-1) = f 0 := by
    simp only [hf]; rw [show θ * (-1 + 1 / 2) = -(θ * (0 + 1 / 2)) by ring, Real.cos_neg]
  have hright : N ≠ 0 → f N = f (N - 1) := by
    intro hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hθN : θ * N = p * π := by rw [hθ]; field_simp
    simp only [hf]
    rw [show θ * (N + 1 / 2) = p * π + θ / 2 by linear_combination hθN,
      show θ * (N - 1 + 1 / 2) = p * π - θ / 2 by linear_combination hθN,
      Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]
    ring
  rw [hmode, heig]
  funext i
  rw [rouseMatrix_mulVec_nat (fun n : ℕ => f n) i, Pi.smul_apply, smul_eq_mul]
  obtain ⟨n, hn⟩ := i
  simp only
  have hN : N ≠ 0 := by omega
  by_cases h0 : n = 0 <;> by_cases hlast : n + 1 < N
  · subst h0
    simp only [ite_true, hlast, ite_true]
    have := hint 0
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, zero_sub] at this ⊢
    linear_combination this + hleft
  · subst h0
    have hN1 : N = 1 := by omega
    simp only [ite_true, hlast, ite_false]
    have := hint 0
    have hr := hright hN
    subst hN1
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, zero_sub, sub_self] at this hr ⊢
    linear_combination this + hleft + hr
  · simp only [h0, ite_false, hlast, ite_true]
    have := hint n
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    linear_combination this
  · simp only [h0, ite_false, hlast]
    have hNn : (N : ℝ) = n + 1 := by exact_mod_cast (show N = n + 1 by omega)
    have hr := hright hN
    rw [hNn, add_sub_cancel_right] at hr
    have := hint n
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    linear_combination this + hr

private lemma rouseMatrix_dotProduct_symm {N : ℕ} (x y : Fin N → ℝ) :
    (rouseMatrix N *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (rouseMatrix N *ᵥ y) := by
  have hT : (rouseMatrix N)ᵀ = rouseMatrix N := (SimpleGraph.isSymm_lapMatrix _ _).eq
  rw [dotProduct_mulVec, ← vecMul_transpose, hT, dotProduct_comm]

/-- The Rouse eigenvalues `λ_0 < λ_1 < … < λ_{N-1}` are strictly increasing, hence distinct. -/
theorem rouseEigenvalue_strictMonoOn (N : ℕ) :
    StrictMonoOn (rouseEigenvalue N) {p | p < N} := by
  intro p hp q hq hpq
  simp only [Set.mem_ofPred_eq] at hp hq
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hq' : (q : ℝ) < N := by exact_mod_cast hq
  have h0 : 0 ≤ (p : ℝ) * π / (2 * N) := by positivity
  have hlt : (p : ℝ) * π / (2 * N) < q * π / (2 * N) := by
    apply div_lt_div_of_pos_right _ (by positivity); nlinarith [Real.pi_pos]
  have hle : (q : ℝ) * π / (2 * N) ≤ π / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hlt
  have hs0 : 0 ≤ Real.sin (p * π / (2 * N)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  unfold rouseEigenvalue
  nlinarith

/-- **Orthogonality of Rouse modes.** For `p ≠ q` in `{0, …, N-1}`, `∑ₙ v_p(n) v_q(n) = 0`. -/
theorem rouseMode_orthogonal {N p q : ℕ} (hp : p < N) (hq : q < N) (hpq : p ≠ q) :
    rouseMode N p ⬝ᵥ rouseMode N q = 0 := by
  have hne : rouseEigenvalue N p ≠ rouseEigenvalue N q :=
    fun h => hpq ((rouseEigenvalue_strictMonoOn N).injOn hp hq h)
  have h := rouseMatrix_dotProduct_symm (rouseMode N p) (rouseMode N q)
  rw [rouseMatrix_mulVec_rouseMode, rouseMatrix_mulVec_rouseMode, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have : (rouseEigenvalue N p - rouseEigenvalue N q) * (rouseMode N p ⬝ᵥ rouseMode N q) = 0 := by
    linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd (sub_eq_zero.1 h') hne
  · exact h'

/-- Each Rouse mode `v_p`, `p < N`, is a nonzero vector (its first entry `cos(pπ/(2N))` is
positive). -/
theorem rouseMode_ne_zero {N p : ℕ} (hp : p < N) : rouseMode N p ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [rouseMode, Nat.cast_zero, zero_add, Pi.zero_apply] at h0
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp' : (p : ℝ) < N := by exact_mod_cast hp
  have hpos : 0 < Real.cos (p * π * (1 / 2) / N) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 ≤ (p : ℝ) * π * (1 / 2) / N := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_iff₀ hN]; nlinarith [Real.pi_pos]
  simp at h0
  linarith

private lemma rouseMode_dotProduct_self_pos {N p : ℕ} (hp : p < N) :
    0 < rouseMode N p ⬝ᵥ rouseMode N p := by
  have hnn : 0 ≤ rouseMode N p ⬝ᵥ rouseMode N p :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.1 h.symm) (rouseMode_ne_zero hp)

/-- The `N` Rouse modes `v_0, …, v_{N-1}` are linearly independent. -/
theorem rouseMode_linearIndependent (N : ℕ) :
    LinearIndependent ℝ (fun p : Fin N => rouseMode N p) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun w => w ⬝ᵥ rouseMode N i) hg
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h
  rw [Finset.sum_eq_single i] at h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact h'
    · exact absurd h' (rouseMode_dotProduct_self_pos i.2).ne'
  · intro j _ hji
    rw [rouseMode_orthogonal j.2 i.2 (fun h => hji (Fin.ext h)), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Eigenbasis.** The `N` Rouse modes span `ℝ^N`; with `rouseMode_linearIndependent` they form
a basis of eigenvectors of the Rouse matrix. -/
theorem rouseMode_span_eq_top (N : ℕ) :
    Submodule.span ℝ (Set.range fun p : Fin N => rouseMode N p) = ⊤ :=
  (rouseMode_linearIndependent N).span_eq_top_of_card_eq_finrank' (by simp)

/-- **Rouse spectrum.** The spectrum of the Rouse matrix is exactly
`{4 sin²(p π / (2N)) | p = 0, …, N-1}`. -/
theorem rouseMatrix_spectrum (N : ℕ) :
    spectrum ℝ (rouseMatrix N) = Set.range fun p : Fin N => rouseEigenvalue N p := by
  rw [← Matrix.spectrum_mulVecLin]
  ext μ
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro hμ
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hw
    obtain ⟨hLw, hw0⟩ := hw
    by_contra hne
    simp only [Set.mem_range, not_exists] at hne
    have horth : ∀ p : Fin N, w ⬝ᵥ rouseMode N p = 0 := by
      intro p
      have h := rouseMatrix_dotProduct_symm w (rouseMode N p)
      rw [hLw, rouseMatrix_mulVec_rouseMode, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul] at h
      have : (μ - rouseEigenvalue N p) * (w ⬝ᵥ rouseMode N p) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd (sub_eq_zero.1 h').symm (hne p)
      · exact h'
    have hmem : w ∈ Submodule.span ℝ (Set.range fun p : Fin N => rouseMode N p) := by
      rw [rouseMode_span_eq_top]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    apply hw0
    apply dotProduct_self_eq_zero.1
    rw [show w ⬝ᵥ w = (∑ i, c i • rouseMode N i) ⬝ᵥ w by rw [hc]]
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [dotProduct_comm, horth p, mul_zero]
  · rintro ⟨p, rfl⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := rouseMode N p)
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    exact ⟨rouseMatrix_mulVec_rouseMode N p, rouseMode_ne_zero p.2⟩

/-- **Zero mode.** `v_0` is the constant vector (uniform translation of the whole chain, i.e. the
centre-of-mass mode) and `λ_0 = 0`. -/
theorem rouse_zeroMode (N : ℕ) : rouseMode N 0 = (fun _ => 1) ∧ rouseEigenvalue N 0 = 0 := by
  refine ⟨?_, ?_⟩
  · funext n; simp [rouseMode]
  · simp [rouseEigenvalue]

/-- The internal modes `p = 1, …, N-1` have positive eigenvalue, so `p = 0` is the only zero mode. -/
theorem rouseEigenvalue_pos {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p < N) : 0 < rouseEigenvalue N p := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hpN' : (p : ℝ) < N := by exact_mod_cast hpN
  have hs : 0 < Real.sin (p * π / (2 * N)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; positivity
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  unfold rouseEigenvalue; positivity

/-- The Rouse relaxation time of mode `p`, `τ_p = ζ / (4 k sin²(p π / (2N)))`, for bead friction
coefficient `ζ` and spring constant `k`. -/
noncomputable def rouseRelaxationTime (ζ k : ℝ) (N p : ℕ) : ℝ :=
  ζ / (4 * k * Real.sin (p * π / (2 * N)) ^ 2)

/-- **Mode decoupling of Rouse dynamics.** Let one Cartesian component of the bead positions,
`R(t) ∈ ℝ^N`, have derivative `R'(t)` and obey the deterministic Rouse equation
`ζ dR/dt = -k L R` (`ζ ≠ 0`). Then the amplitude `X_p(t) = v_p · R(t)` of every mode obeys
`dX_p/dt = -(k λ_p/ζ) X_p`, hence `X_p(t) = exp(-k λ_p t / ζ) X_p(0)`. -/
theorem rouse_modeAmplitude {N : ℕ} (p : ℕ) {ζ k : ℝ} (hζ : ζ ≠ 0)
    (R R' : ℝ → Fin N → ℝ) (hderiv : ∀ t, HasDerivAt R (R' t) t)
    (heq : ∀ t, ζ • R' t = -k • (rouseMatrix N *ᵥ R t)) (t : ℝ) :
    rouseMode N p ⬝ᵥ R t =
      Real.exp (-(k * rouseEigenvalue N p / ζ) * t) * (rouseMode N p ⬝ᵥ R 0) := by
  set v := rouseMode N p
  set a : ℝ := -(k * rouseEigenvalue N p / ζ)
  have hX : ∀ s, HasDerivAt (fun s => v ⬝ᵥ R s) (a * (v ⬝ᵥ R s)) s := by
    intro s
    have hcomp : ∀ i, HasDerivAt (fun s => R s i) (R' s i) s := fun i => hasDerivAt_pi.1 (hderiv s) i
    have hsum : HasDerivAt (fun s => ∑ i, v i * R s i) (∑ i, v i * R' s i) s :=
      HasDerivAt.fun_sum fun i _ => (hcomp i).const_mul (v i)
    have hR' : R' s = (-(k / ζ)) • (rouseMatrix N *ᵥ R s) := by
      calc R' s = ζ⁻¹ • (ζ • R' s) := by rw [smul_smul, inv_mul_cancel₀ hζ, one_smul]
        _ = (-(k / ζ)) • (rouseMatrix N *ᵥ R s) := by rw [heq s, smul_smul]; congr 1; ring
    have hval : v ⬝ᵥ R' s = a * (v ⬝ᵥ R s) := by
      rw [hR', dotProduct_smul, ← rouseMatrix_dotProduct_symm, rouseMatrix_mulVec_rouseMode,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
      simp only [a]; ring
    rw [← hval]
    exact hsum
  set g : ℝ → ℝ := fun s => Real.exp (-a * s) * (v ⬝ᵥ R s)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have he : HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * s) * -a) s := by
      have := ((hasDerivAt_id s).const_mul (-a)).exp
      simpa using this
    convert he.mul (hX s) using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simp only [g, mul_zero, neg_mul, neg_zero, Real.exp_zero, one_mul] at hconst
  calc v ⬝ᵥ R t = Real.exp (a * t) * (Real.exp (-(a * t)) * (v ⬝ᵥ R t)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (a * t) * (v ⬝ᵥ R 0) := by rw [hconst]

/-- **Rouse relaxation times.** Under the deterministic Rouse equation, the amplitude of internal
mode `p = 1, …, N-1` has the exponential form `X_p(t) = exp(-t/τ_p) X_p(0)` with
`τ_p = ζ / (4 k sin²(p π / (2N)))`. -/
theorem rouse_modeDecay {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p < N) {ζ k : ℝ} (hζ : ζ ≠ 0) (hk : k ≠ 0)
    (R R' : ℝ → Fin N → ℝ) (hderiv : ∀ t, HasDerivAt R (R' t) t)
    (heq : ∀ t, ζ • R' t = -k • (rouseMatrix N *ᵥ R t)) (t : ℝ) :
    rouseMode N p ⬝ᵥ R t =
      Real.exp (-t / rouseRelaxationTime ζ k N p) * (rouseMode N p ⬝ᵥ R 0) := by
  rw [rouse_modeAmplitude p hζ R R' hderiv heq t]
  congr 2
  have hl := (rouseEigenvalue_pos hp1 hpN).ne'
  unfold rouseEigenvalue at hl
  unfold rouseRelaxationTime rouseEigenvalue
  have hs : Real.sin (p * π / (2 * N)) ^ 2 ≠ 0 := by
    intro h; apply hl; rw [h, mul_zero]
  field_simp

/-- **Centre of mass is conserved.** Under the deterministic Rouse equation the sum of the bead
coordinates (`N` times the centre of mass) does not change: the `p = 0` mode does not relax. -/
theorem rouse_centreOfMass_const {N : ℕ} {ζ k : ℝ} (hζ : ζ ≠ 0)
    (R R' : ℝ → Fin N → ℝ) (hderiv : ∀ t, HasDerivAt R (R' t) t)
    (heq : ∀ t, ζ • R' t = -k • (rouseMatrix N *ᵥ R t)) (t : ℝ) :
    ∑ n, R t n = ∑ n, R 0 n := by
  have h := rouse_modeAmplitude 0 hζ R R' hderiv heq t
  simpa [(rouse_zeroMode N).1, (rouse_zeroMode N).2, dotProduct] using h

/-- **Eigenvalue bounds.** For `p ≤ N`, `4 (p/N)² ≤ λ_p ≤ (p π / N)²` (Jordan's inequality). -/
theorem rouseEigenvalue_bounds {N p : ℕ} (hN : 0 < N) (hpN : p ≤ N) :
    4 * ((p : ℝ) / N) ^ 2 ≤ rouseEigenvalue N p ∧ rouseEigenvalue N p ≤ ((p : ℝ) * π / N) ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpN' : (p : ℝ) ≤ N := by exact_mod_cast hpN
  set x : ℝ := p * π / (2 * N) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ π / 2 := by
    rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have hlo := Real.mul_le_sin hx0 hx1
  have hhi := Real.sin_le hx0
  have hlo0 : 0 ≤ 2 / π * x := by have := Real.pi_pos; positivity
  have e1 : 2 / π * x = p / N := by rw [hx]; field_simp
  have e2 : 2 * x = p * π / N := by rw [hx]; field_simp
  unfold rouseEigenvalue
  rw [← hx]
  constructor
  · rw [← e1]; nlinarith
  · rw [← e2]; nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])]

/-- **Long-chain limit of the eigenvalues.** For fixed `p`, `N² λ_p = 4 N² sin²(pπ/(2N)) → p² π²`
as `N → ∞`; equivalently `N² sin²(pπ/(2N)) → p² π²/4`. -/
theorem rouseEigenvalue_scaling (p : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * rouseEigenvalue N p) atTop (𝓝 ((p * π) ^ 2)) := by
  set a : ℝ := p * π / 2 with ha
  have key : Tendsto (fun N : ℕ => (N : ℝ) * Real.sin (a / N)) atTop (𝓝 a) := by
    rcases eq_or_ne a 0 with h0 | h0
    · simp [h0]
    have h1 : Tendsto (fun N : ℕ => a / (N : ℝ)) atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨tendsto_const_div_atTop_nhds_zero_nat a, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      exact div_ne_zero h0 this
    have h2 := (Real.tendsto_sin_div_nhdsNE_zero.comp h1).const_mul a
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [Function.comp_apply]
    field_simp
  have h3 := (key.pow 2).const_mul 4
  have e : 4 * a ^ 2 = (p * π) ^ 2 := by rw [ha]; ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold rouseEigenvalue
  rw [show (p : ℝ) * π / (2 * N) = a / N by rw [ha]; field_simp]
  ring

/-- **`τ_p ≈ τ_1 / p²` for long chains.** For fixed `p ≥ 1` and `ζ, k ≠ 0`,
`τ_1 / τ_p → p²` as `N → ∞`. -/
theorem rouseRelaxationTime_ratio {p : ℕ} (hp : 1 ≤ p) {ζ k : ℝ} (hζ : ζ ≠ 0) (hk : k ≠ 0) :
    Tendsto (fun N : ℕ => rouseRelaxationTime ζ k N 1 / rouseRelaxationTime ζ k N p) atTop
      (𝓝 ((p : ℝ) ^ 2)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlim := (rouseEigenvalue_scaling p).div (rouseEigenvalue_scaling 1)
    (by have := Real.pi_pos; positivity)
  have e : ((p : ℝ) * π) ^ 2 / (((1 : ℕ) : ℝ) * π) ^ 2 = (p : ℝ) ^ 2 := by
    have := Real.pi_pos.ne'; field_simp; simp
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop p] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h1 := (rouseEigenvalue_pos (le_refl 1) (show 1 < N by omega)).ne'
  have hpp := (rouseEigenvalue_pos hp hN).ne'
  unfold rouseEigenvalue at h1 hpp
  unfold rouseRelaxationTime
  have s1 : Real.sin ((1 : ℕ) * π / (2 * N)) ^ 2 ≠ 0 := fun h => h1 (by rw [h, mul_zero])
  have sp : Real.sin (p * π / (2 * N)) ^ 2 ≠ 0 := fun h => hpp (by rw [h, mul_zero])
  simp only [Pi.div_apply, rouseEigenvalue, Nat.cast_one] at s1 ⊢
  field_simp

end Coelestis.SoftMatter
