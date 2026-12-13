import Coelestis.QuantumFoundations.WignerTwoNPlusOne

/-!
# CR-04 · Møller–Plesset perturbation theory (proof)

Proofs of the statements in `CoelestisStatements/Correlation/MollerPlesset.lean`, under the same
names; definitions, the setting and what is not covered are documented there. Catalogue id CR-04.

**Proof sketch.**
* MP1 = HF: the order-0 Rayleigh–Schrödinger equation at the reference gives `E⁽¹⁾ = W_gg`
  (QM-08 `rsEquations_coefficientEquations`), and `⟨Φ₀|H|Φ₀⟩ = e_g + W_gg`.
* MP2: QM-08 `rsEquations_low_orders` (via fqchem's `nondegenerateExpansion`, QM-06) gives
  `E⁽²⁾ = quadraticShift = Σ_{n≠g} |W_ng|² / (e_g − e_n)`; its sign is termwise.
* Brillouin: for `n ≠ g`, `H_ng = W_ng`, so singles and higher than doubles drop out of the sum.
* Spin-orbital formula: the double excitations of `occ` are in bijection with pairs
  `(I, B)` of two-element subsets `I ⊆ occ`, `B ⊆ occᶜ` via `s = (occ \ I) ∪ B`; each pair is hit by
  four ordered quadruples `(i, j, a, b)` (`sum_offDiag_pair`, used twice), and antisymmetry kills
  the terms with `i = j` or `a = b`. The energy denominator is `Finset.sum_sdiff_sub_sum_sdiff`.
* Aufbau: `|s \ occ| = |occ \ s| = k ≥ 1`, and `Σ_{s \ occ} ε > k · max_{occ \ s} ε ≥ Σ_{occ \ s} ε`.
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
  have hlin := (rsEquations_coefficientEquations e W g ψ E hRS).linear g
  simp only [↓reduceIte, mul_one] at hlin
  have hE1 : E 1 = W g g := by linear_combination -hlin
  rw [hRS.reference, hRS.zeroth, hE1]
  simp [mpHamiltonian, dotProduct, Pi.single_apply]

/-- **CR-04.2 · Second-order energy.** For a non-degenerate reference and Hermitian `W`, the
second-order Rayleigh–Schrödinger energy is the MP2 energy
`E⁽²⁾ = −Σ_{n ≠ g} |W_ng|² / (e_n − e_g)`. -/
theorem mp_second_order {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (W : Matrix ι ι ℂ) (g : ι) (hnd : Nondegenerate e g) (hW : W.IsHermitian)
    (ψ : ℕ → ι → ℂ) (E : ℕ → ℂ) (hRS : RSEquations e W g ψ E) :
    E 2 = (mp2Energy e W g : ℂ) := by
  obtain ⟨-, -, h2⟩ := rsEquations_low_orders e W g hnd hW ψ E hRS
  rw [h2, mp2Energy, quadraticShift]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← div_neg, neg_sub]

/-- **CR-04.3 · Sign of the formal second-order sum.** If the reference is a ground state of `H₀`
(`e_g ≤ e_n` for all `n`), the totalized sum is nonpositive; its physical MP2 interpretation requires nondegeneracy. -/
theorem mp2Energy_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (W : Matrix ι ι ℂ) (g : ι) (hground : ∀ n, e g ≤ e n) :
    mp2Energy e W g ≤ 0 := by
  rw [mp2Energy, neg_nonpos]
  exact Finset.sum_nonneg fun n _ =>
    div_nonneg (Complex.normSq_nonneg _) (sub_nonneg.mpr (hground n))

/-- **CR-04.4 · Strictly negative MP2 energy.** If the reference is the strict ground state of
`H₀` and `W` couples it to some other configuration, then `E⁽²⁾ < 0`. -/
theorem mp2Energy_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (W : Matrix ι ι ℂ) (g : ι) (hground : ∀ n, n ≠ g → e g < e n)
    (hcouple : ∃ n, n ≠ g ∧ W n g ≠ 0) :
    mp2Energy e W g < 0 := by
  rw [mp2Energy, neg_lt_zero]
  obtain ⟨n, hn, hWn⟩ := hcouple
  refine Finset.sum_pos' (fun m hm => div_nonneg (Complex.normSq_nonneg _)
    (sub_pos.mpr (hground m (Finset.ne_of_mem_erase hm))).le)
    ⟨n, Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩,
      div_pos (Complex.normSq_pos.mpr hWn) (sub_pos.mpr (hground n hn))⟩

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
  have hoff : ∀ n, n ≠ g → mpHamiltonian e W n g = W n g := by
    intro n hn; simp [mpHamiltonian, Matrix.diagonal_apply_ne _ hn]
  rw [mp2Energy]
  congr 1
  symm
  apply Finset.sum_subset
  · intro n hn
    rw [Finset.mem_filter] at hn
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
    have := (hexc n).mpr h
    omega
  · intro n hn hnot
    have hng := Finset.ne_of_mem_erase hn
    have h2 : exc n ≠ 2 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h0 : exc n ≠ 0 := fun h => hng ((hexc n).mp h)
    have hWn : W n g = 0 := by
      rw [← hoff n hng]
      rcases Nat.lt_or_ge 2 (exc n) with h | h
      · exact hTwoBody n h
      · exact hBrillouin n (by omega)
    simp [hWn]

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

/-! ### Auxiliary lemmas -/

/-- Two `N`-electron determinants differ by equally many orbitals in each direction. -/
private theorem card_sdiff_eq {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ}
    (g s : Determinant σ N) : (s.val \ g.val).card = (g.val \ s.val).card := by
  have h1 := Finset.card_sdiff_add_card_inter s.val g.val
  have h2 := Finset.card_sdiff_add_card_inter g.val s.val
  rw [Finset.inter_comm] at h2
  rw [s.2] at h1
  rw [g.2] at h2
  omega

/-- A determinant with no orbital outside the reference is the reference. -/
private theorem eq_of_sdiff_empty {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ}
    (s g : Determinant σ N) (h : s.val \ g.val = ∅) : s = g := by
  rw [Finset.sdiff_eq_empty_iff_subset] at h
  exact Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [s.2, g.2]))

/-- Ordered pairs of distinct elements count each two-element subset twice. -/
private theorem sum_offDiag_pair {σ : Type*} [DecidableEq σ] (X : Finset σ) (h : Finset σ → ℝ) :
    ∑ i ∈ X, ∑ j ∈ X, (if i = j then 0 else h {i, j}) = 2 * ∑ P ∈ X.powersetCard 2, h P := by
  induction X using Finset.induction_on with
  | empty =>
    rw [Finset.powersetCard_eq_empty.mpr (by simp)]
    simp
  | insert x Y hx ih =>
    have hdisj : Disjoint (Y.powersetCard 2) ((Y.powersetCard 1).image (insert x)) := by
      rw [Finset.disjoint_left]
      intro P hP hP'
      obtain ⟨Q, -, rfl⟩ := Finset.mem_image.mp hP'
      exact hx ((Finset.mem_powersetCard.mp hP).1 (Finset.mem_insert_self x Q))
    have himg : (Y.powersetCard 1).image (insert x) = Y.image (fun j => ({x, j} : Finset σ)) := by
      rw [Finset.powersetCard_one, Finset.map_eq_image, Finset.image_image]
      rfl
    have hinj : Set.InjOn (fun j => ({x, j} : Finset σ)) Y := by
      intro a ha b hb hab
      have hmem : a ∈ ({x, b} : Finset σ) := by
        simp only at hab
        rw [← hab]
        simp
      rcases Finset.mem_insert.mp hmem with h' | h'
      · exact absurd (h' ▸ ha) hx
      · exact Finset.mem_singleton.mp h'
    have h1 : ∑ j ∈ Y, (if x = j then 0 else h {x, j}) = ∑ j ∈ Y, h {x, j} :=
      Finset.sum_congr rfl fun j hj => by
        have hxj : x ≠ j := fun hxj => hx (hxj ▸ hj)
        simp [hxj]
    have h2 : ∑ i ∈ Y, (if i = x then 0 else h {i, x}) = ∑ j ∈ Y, h {x, j} :=
      Finset.sum_congr rfl fun i hi => by
        have hix : i ≠ x := fun hix => hx (hix ▸ hi)
        simp [hix, Finset.pair_comm]
    rw [Finset.powersetCard_succ_insert hx 1, Finset.sum_union hdisj, himg,
      Finset.sum_image hinj, mul_add, ← ih, Finset.sum_insert hx, Finset.sum_insert hx]
    have hxx : (if x = x then (0 : ℝ) else h {x, x}) = 0 := by simp
    rw [hxx, zero_add, h1]
    simp_rw [Finset.sum_insert hx]
    rw [Finset.sum_add_distrib, h2]
    ring

/-- **CR-04.6 · Energy denominator of a double excitation.** If `s` is the double excitation
`ij → ab` of `g` (`occ \ s = {i, j}`, `s \ occ = {a, b}`), then
`E_s⁽⁰⁾ − E⁽⁰⁾ = ε_a + ε_b − ε_i − ε_j`. -/
theorem detEnergy_double {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} (ε : σ → ℝ)
    (g s : Determinant σ N) (i j a b : σ) (hij : i ≠ j) (hab : a ≠ b)
    (hocc : g.val \ s.val = {i, j}) (hvirt : s.val \ g.val = {a, b}) :
    detEnergy ε s - detEnergy ε g = ε a + ε b - ε i - ε j := by
  unfold detEnergy
  rw [← Finset.sum_sdiff_sub_sum_sdiff, hocc, hvirt, Finset.sum_pair hab, Finset.sum_pair hij]
  ring

/-- **CR-04.7 · Aufbau reference is the non-degenerate ground state of `F`.** If every occupied
orbital energy lies below every virtual one, every other `N`-electron determinant has strictly
higher zeroth-order energy. -/
theorem detEnergy_lt_of_aufbau {σ : Type*} [Fintype σ] [DecidableEq σ] {N : ℕ} (ε : σ → ℝ)
    (g : Determinant σ N) (haufbau : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a)
    (s : Determinant σ N) (hs : s ≠ g) :
    detEnergy ε g < detEnergy ε s := by
  have hcard := card_sdiff_eq g s
  have hne : (g.val \ s.val).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    exact hs (eq_of_sdiff_empty s g (by rw [← Finset.card_eq_zero, hcard, h, Finset.card_empty]))
  obtain ⟨c, hc, hcmax⟩ := Finset.exists_max_image (g.val \ s.val) ε hne
  have hne' : (s.val \ g.val).Nonempty := by
    rw [← Finset.card_pos, hcard]; exact Finset.card_pos.mpr hne
  rw [← sub_pos]
  unfold detEnergy
  rw [← Finset.sum_sdiff_sub_sum_sdiff, sub_pos]
  calc ∑ x ∈ g.val \ s.val, ε x ≤ (g.val \ s.val).card • ε c :=
        Finset.sum_le_card_nsmul _ _ _ hcmax
    _ = ∑ _x ∈ s.val \ g.val, ε c := by rw [Finset.sum_const, hcard]
    _ < ∑ x ∈ s.val \ g.val, ε x := Finset.sum_lt_sum_of_nonempty hne' fun a ha =>
        haufbau c (Finset.mem_sdiff.mp hc).1 a (Finset.mem_sdiff.mp ha).2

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
  classical
  set occ := g.val with hocc_def
  have hN : occ.card = N := g.2
  -- Excitation-rank zero is the reference.
  have hexc : ∀ n, excitationRank g n = 0 ↔ n = g := by
    intro n
    constructor
    · intro h
      exact eq_of_sdiff_empty n g (Finset.card_eq_zero.mp h)
    · rintro rfl; simp [excitationRank]
  -- Step A: only doubles.
  let F : Determinant σ N → ℝ := fun s =>
    Complex.normSq (W s g) / (detEnergy ε g - detEnergy ε s)
  have hA : mp2Energy (detEnergy ε) W g =
      ∑ s ∈ Finset.univ.filter (fun s => excitationRank g s = 2), F s := by
    rw [mp2Energy_doubles _ W g _ hexc hBrillouin hTwoBody, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [F]
    rw [← div_neg, neg_sub]
  let F' : Finset σ → ℝ := fun t => if h : t.card = N then F ⟨t, h⟩ else 0
  -- Set identities for the excitation `occ → (occ \ I) ∪ B`.
  have hmem : ∀ I ∈ occ.powersetCard 2, ∀ B ∈ occᶜ.powersetCard 2,
      (∀ x ∈ I, x ∈ occ) ∧ (∀ x ∈ B, x ∉ occ) := by
    intro I hI B hB
    refine ⟨fun x hx => (Finset.mem_powersetCard.mp hI).1 hx, fun x hx => ?_⟩
    exact Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hB).1 hx)
  have hsd1 : ∀ I ∈ occ.powersetCard 2, ∀ B ∈ occᶜ.powersetCard 2,
      occ \ ((occ \ I) ∪ B) = I := by
    intro I hI B hB
    obtain ⟨hIo, hBv⟩ := hmem I hI B hB
    ext x
    have h1 := hIo x
    have h2 := hBv x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsd2 : ∀ I ∈ occ.powersetCard 2, ∀ B ∈ occᶜ.powersetCard 2,
      ((occ \ I) ∪ B) \ occ = B := by
    intro I hI B hB
    obtain ⟨-, hBv⟩ := hmem I hI B hB
    ext x
    have h2 := hBv x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hcardU : ∀ I ∈ occ.powersetCard 2, ∀ B ∈ occᶜ.powersetCard 2,
      ((occ \ I) ∪ B).card = N := by
    intro I hI B hB
    obtain ⟨hIo, hBv⟩ := hmem I hI B hB
    have hIsub : I ⊆ occ := fun x hx => hIo x hx
    have hdisj : Disjoint (occ \ I) B := by
      rw [Finset.disjoint_left]
      intro x hx hxB
      exact hBv x hxB (Finset.mem_sdiff.mp hx).1
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub,
      (Finset.mem_powersetCard.mp hI).2, (Finset.mem_powersetCard.mp hB).2, hN]
    have := Finset.card_le_card hIsub
    rw [(Finset.mem_powersetCard.mp hI).2, hN] at this
    omega
  -- Step B: each term of the spin-orbital sum is the contribution of one double excitation.
  have hB : ∀ i ∈ occ, ∀ j ∈ occ, ∀ a ∈ occᶜ, ∀ b ∈ occᶜ, i ≠ j → a ≠ b →
      Complex.normSq (A i j a b) / (ε i + ε j - ε a - ε b) = F' ((occ \ {i, j}) ∪ {a, b}) := by
    intro i hi j hj a ha b hb hij hab
    have hI : ({i, j} : Finset σ) ∈ occ.powersetCard 2 := by
      rw [Finset.mem_powersetCard, Finset.card_pair hij]
      refine ⟨fun x hx => ?_, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hi
      · rw [Finset.mem_singleton.mp hx]; exact hj
    have hBm : ({a, b} : Finset σ) ∈ occᶜ.powersetCard 2 := by
      rw [Finset.mem_powersetCard, Finset.card_pair hab]
      refine ⟨fun x hx => ?_, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [Finset.mem_singleton.mp hx]; exact hb
    have hc := hcardU _ hI _ hBm
    simp only [F', F, hc, ↓reduceDIte]
    set s : Determinant σ N := ⟨(occ \ {i, j}) ∪ {a, b}, hc⟩
    have h1 : g.val \ s.val = {i, j} := hsd1 _ hI _ hBm
    have h2 : s.val \ g.val = {a, b} := hsd2 _ hI _ hBm
    rw [hDoubles s i j a b hij hab h1 h2]
    congr 1
    have := detEnergy_double ε g s i j a b hij hab h1 h2
    linarith
  -- Step C: count the four orderings of each double excitation.
  have hdiag : ∀ i j a b, (i = j ∨ a = b) →
      Complex.normSq (A i j a b) / (ε i + ε j - ε a - ε b) = 0 := by
    intro i j a b h
    have hz : A i j a b = 0 := by
      rcases h with rfl | rfl
      · have := hAocc i i a b; linear_combination this / 2
      · have := hAvirt i j a a; linear_combination this / 2
    simp [hz]
  have hC : ∑ i ∈ occ, ∑ j ∈ occ, ∑ a ∈ occᶜ, ∑ b ∈ occᶜ,
      Complex.normSq (A i j a b) / (ε i + ε j - ε a - ε b) =
      4 * ∑ I ∈ occ.powersetCard 2, ∑ B ∈ occᶜ.powersetCard 2, F' ((occ \ I) ∪ B) := by
    have step : ∀ i ∈ occ, ∀ j ∈ occ, ∑ a ∈ occᶜ, ∑ b ∈ occᶜ,
        Complex.normSq (A i j a b) / (ε i + ε j - ε a - ε b) =
        if i = j then 0 else
          2 * ∑ B ∈ occᶜ.powersetCard 2, F' ((occ \ {i, j}) ∪ B) := by
      intro i hi j hj
      split_ifs with hij
      · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
          hdiag i j a b (Or.inl hij)
      · refine Eq.trans ?_ (sum_offDiag_pair occᶜ (fun B => F' ((occ \ {i, j}) ∪ B)))
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        split_ifs with hab
        · exact hdiag i j a b (Or.inr hab)
        · exact hB i hi j hj a ha b hb hij hab
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => step i hi j hj]
    refine (sum_offDiag_pair occ
      (fun I => 2 * ∑ B ∈ occᶜ.powersetCard 2, F' ((occ \ I) ∪ B))).trans ?_
    rw [← Finset.mul_sum]
    ring
  -- Step D: pairs (I, B) are the double excitations.
  have hD : ∑ I ∈ occ.powersetCard 2, ∑ B ∈ occᶜ.powersetCard 2, F' ((occ \ I) ∪ B) =
      ∑ s ∈ Finset.univ.filter (fun s => excitationRank g s = 2), F s := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij'
      (fun p hp => (⟨(occ \ p.1) ∪ p.2,
        hcardU p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2⟩ :
          Determinant σ N))
      (fun s _ => (occ \ s.val, s.val \ occ)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show ((occ \ p.1 ∪ p.2) \ occ).card = 2
      rw [hsd2 _ hp.1 _ hp.2]
      exact (Finset.mem_powersetCard.mp hp.2).2
    · intro s hs
      have hs : (s.val \ occ).card = 2 := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.sdiff_subset, ?_⟩, ⟨fun x hx => ?_, hs⟩⟩
      · rw [← card_sdiff_eq g s]; exact hs
      · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    · intro p hp
      rw [Finset.mem_product] at hp
      exact Prod.ext (hsd1 _ hp.1 _ hp.2) (hsd2 _ hp.1 _ hp.2)
    · intro s _
      apply Subtype.ext
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    · intro p hp
      rw [Finset.mem_product] at hp
      simp only [F', hcardU p.1 hp.1 p.2 hp.2, ↓reduceDIte]
  rw [hA, ← hD, hC]
  ring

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
  have hnd : Nondegenerate (detEnergy ε) g := fun i hi =>
    ne_of_gt (detEnergy_lt_of_aufbau ε g haufbau i hi)
  have hformula := mp2_spinOrbital ε W g A hAocc hAvirt hBrillouin hTwoBody hDoubles
  refine ⟨hRS.zeroth, mp_zeroth_plus_first _ W g ψ E hRS, ?_, ?_⟩
  · rw [mp_second_order _ W g hnd hW ψ E hRS, hformula]
  · rw [← hformula]
    refine mp2Energy_nonpos _ W g fun n => ?_
    by_cases hn : n = g
    · rw [hn]
    · exact (detEnergy_lt_of_aufbau ε g haufbau n hn).le

end Coelestis.Correlation
