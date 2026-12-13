import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Annulene orbital filling and electrocyclic selection rules

## ModelAssumptions

The ring is planar and rigid, with independent electrons, uniform nearest-neighbor
coupling, and no Jahn–Teller distortion. The closed-form Hückel spectrum is model
data. The chemical convention is `β < 0`. Each spatial orbital can hold two
electrons. The filling results describe this fixed spectrum. Degeneracy alone
does not select a particular many-electron configuration.

For the open chain, terminal p_z axes are parallel. The conrotatory C₂ axis lies
in the molecular plane and passes through the midpoint of the forming or breaking
bond, bisecting it. A half-turn reverses the right p_z lobe sign. The disrotatory
mirror plane is perpendicular to the molecular plane and bisects the bond,
preserving the lobe sign. Positive terminal overlap defines bonding. Thermal
selection uses the HOMO and single photoexcitation promotes one electron to the
next orbital. These assumptions concern frontier-orbital symmetry and filling.

## Results

With these conventions, the bonding indices satisfy `4*k < N ∨ 3*N < 4*k`.
The thermal selection is conrotatory for `4*n` and disrotatory for `4*n+2`.
-/

noncomputable section

namespace ChemPaperLib.OrganicAndInorganic.AromaticityAndPericyclic

/-- Hückel energy of the ring orbital with index `k`. -/
def orb (N : ℕ) (α β : ℝ) (k : ℕ) : ℝ := α + 2 * β * Real.cos (2 * Real.pi * k / N)

/-- Indices in the two open bonding sectors of the ring spectrum. -/
def isBondingIndex (N k : ℕ) : Prop := 4 * k < N ∨ 3 * N < 4 * k

/-- Indices in the open antibonding sector of the ring spectrum. -/
def isAntibondingIndex (N k : ℕ) : Prop := N < 4 * k ∧ 4 * k < 3 * N

/-- Occupied orbitals in the closed shell of a `4*n+2` ring. -/
def closedShellSet (n : ℕ) : Finset ℕ :=
  {0} ∪ Finset.Icc 1 n ∪ (Finset.Icc 1 n).image (fun k => 4 * n + 2 - k)

/-- Unnormalized orbital coefficient at site `j` of an open chain. -/
def linearCoeff (N k j : ℕ) : ℝ :=
  Real.sin (Real.pi * (k : ℝ) * (j : ℝ) / ((N : ℝ) + 1))

/-- Coefficient at site one. -/
def leftCoeff (N k : ℕ) : ℝ := Real.sin (Real.pi * (k : ℝ) / ((N : ℝ) + 1))

/-- Sign under reflection of the chain around its midpoint. -/
def mirrorParity (k : ℕ) : ℝ := (-1 : ℝ) ^ (k + 1)

/-- Positive end overlap with the right lobe reversed by conrotation. -/
def conrotBonding (N k : ℕ) : Prop := 0 < linearCoeff N k 1 * (-(linearCoeff N k N))

/-- Positive end overlap with the right lobe preserved by disrotation. -/
def disrotBonding (N k : ℕ) : Prop := 0 < linearCoeff N k 1 * linearCoeff N k N

-- Compare a ring angle with any integer multiple of a quarter-turn.
private theorem quarter_turn_bounds (N k q : ℕ) (hN : 0 < N) :
    (2 * Real.pi * k / N < q * Real.pi / 2 ↔ 4 * k < q * N) ∧
    (q * Real.pi / 2 < 2 * Real.pi * k / N ↔ q * N < 4 * k) := by
  have h : 0 < (N : ℝ) := by exact_mod_cast hN
  let s := Real.pi / (2 * N)
  have hs : 0 < s := by dsimp [s]; positivity
  have ha : 2 * Real.pi * k / N = s * (4 * k) := by dsimp [s]; ring
  have hq : q * Real.pi / 2 = s * (q * (N : ℝ)) := by
    dsimp [s]
    field_simp
  rw [ha, hq, mul_lt_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs]
  exact_mod_cast And.intro Iff.rfl Iff.rfl

private theorem cos_pos_one_turn {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ ≤ 2 * Real.pi) :
    0 < Real.cos θ ↔ θ < Real.pi / 2 ∨ 3 * Real.pi / 2 < θ := by
  constructor
  · intro h
    by_contra! hmiddle
    exact (Real.cos_nonpos_of_pi_div_two_le_of_le hmiddle.1 (by linarith [hmiddle.2])).not_gt h
  · rintro (h | h)
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
    · rw [← Real.cos_two_pi_sub θ]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

theorem orb_lt_alpha_iff (N k : ℕ) (α β : ℝ) (hN : 0 < N) (hβ : β < 0) (hk : k < N) :
    (orb N α β k < α ↔ 4 * k < N ∨ 3 * N < 4 * k) := by
  have hturn := (quarter_turn_bounds N k 4 hN).1.mpr (by omega)
  have hquarter := (quarter_turn_bounds N k 1 hN).1
  simp only [Nat.cast_one, one_mul] at hquarter
  have hthree := (quarter_turn_bounds N k 3 hN).2
  norm_num only [Nat.cast_ofNat] at hturn hthree
  have hneg : 2 * β < 0 := by linarith
  simp only [orb, add_lt_iff_neg_left, mul_neg_iff, hneg, not_lt_of_gt hneg, false_and,
    true_and, false_or]
  rw [cos_pos_one_turn (by positivity) (by linarith), hquarter, hthree]

private theorem closedShell_intervals (n : ℕ) :
    closedShellSet n = Finset.range (n + 1) ∪ Finset.Ico (3 * n + 2) (4 * n + 2) := by
  ext k
  simp only [closedShellSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ((rfl | hk) | ⟨j, hj, rfl⟩) <;> omega
  · rintro (hk | hk)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨4 * n + 2 - k, by omega, by omega⟩

theorem closedShellSet_eq_lowEnergy (n : ℕ) (hn : 1 ≤ n) (α β : ℝ) (hβ : β < 0)
    (k : Fin (4 * n + 2)) :
    (k.val ∈ closedShellSet n ↔ orb (4 * n + 2) α β k.val < α) := by
  rw [orb_lt_alpha_iff _ _ _ _ (by omega) hβ k.isLt, closedShell_intervals]
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  omega

private theorem card_range_union_Ico (a b c : ℕ) (hab : a ≤ b) :
    (Finset.range a ∪ Finset.Ico b c).card = a + (c - b) := by
  rw [Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
  exact Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_range.mp hx).not_ge (hab.trans (Finset.mem_Ico.mp hy).1)

theorem annulene_4n2 (n : ℕ) (hn : 1 ≤ n) :
    (closedShellSet n).card = 2 * n + 1 ∧ 2 * (closedShellSet n).card = 4 * n + 2 := by
  rw [closedShell_intervals, card_range_union_Ico _ _ _ (by omega)]
  omega

theorem annulene_4n2_gap (n : ℕ) (hn : 1 ≤ n) (α β : ℝ) (hβ : β < 0) :
    orb (4 * n + 2) α β (n + 1) > α ∧ orb (4 * n + 2) α β n < α := by
  refine ⟨?_, (orb_lt_alpha_iff _ _ _ _ (by omega) hβ (by omega)).2 (by omega)⟩
  have hlo := (quarter_turn_bounds (4 * n + 2) (n + 1) 1 (by omega)).2.mpr (by omega)
  have hhi := (quarter_turn_bounds (4 * n + 2) (n + 1) 3 (by omega)).1.mpr (by omega)
  simp only [Nat.cast_one, one_mul] at hlo
  norm_num only [Nat.cast_ofNat] at hhi
  have hc := Real.cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith)
  exact lt_add_of_pos_right _ (mul_pos_of_neg_of_neg (by linarith) hc)

theorem annulene_4n_degenerate (n : ℕ) (hn : 1 ≤ n) (α β : ℝ) :
    orb (4 * n) α β n = α ∧ orb (4 * n) α β (3 * n) = α ∧ n ≠ 3 * n := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h₁ : 2 * Real.pi * n / (4 * n) = Real.pi / 2 := by field_simp; norm_num
  have h₃ : 2 * Real.pi * (3 * n) / (4 * n) = Real.pi / 2 + Real.pi := by field_simp; ring
  simp only [orb, Nat.cast_mul, Nat.cast_ofNat, h₁, h₃, Real.cos_add_pi, Real.cos_pi_div_two,
    neg_zero, mul_zero, add_zero, true_and]
  omega

theorem annulene_4n_bondingCount (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.range (4 * n)).filter (fun k => 4 * k < 4 * n ∨ 3 * (4 * n) < 4 * k)).card =
      2 * n - 1 := by
  have hset : (Finset.range (4 * n)).filter (fun k => 4 * k < 4 * n ∨ 3 * (4 * n) < 4 * k) =
      Finset.range n ∪ Finset.Ico (3 * n + 1) (4 * n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hset, card_range_union_Ico _ _ _ (by omega)]
  omega

theorem mirror_parity (N k j : ℕ) (hN : 1 ≤ N) (hk : k ≤ N) (hj : 1 ≤ j) (hj' : j ≤ N) :
    linearCoeff N k (N + 1 - j) = mirrorParity k * linearCoeff N k j := by
  have hindices : k ≤ N ∧ j ∈ Set.Icc 1 N := ⟨hk, hj, hj'⟩
  unfold linearCoeff mirrorParity
  rw [Nat.cast_sub (hindices.2.2.trans (Nat.le_succ N)), Nat.cast_succ]
  have hangle : Real.pi * k * ((N + 1 : ℝ) - j) / (N + 1) =
      k * Real.pi - Real.pi * k * j / (N + 1) := by
    have h : (N : ℝ) + 1 ≠ 0 := by exact_mod_cast (Nat.add_pos_left hN 1).ne'
    field_simp
  rw [hangle, Real.sin_nat_mul_pi_sub, pow_succ]
  ring

-- The positive left endpoint fixes the sign reference for both overlaps.
private theorem endpoint_signs (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N) :
    0 < linearCoeff N k 1 ∧ linearCoeff N k N = mirrorParity k * linearCoeff N k 1 := by
  refine ⟨?_, by simpa using mirror_parity N k 1 hN hkN le_rfl hN⟩
  have hden : 0 < (N : ℝ) + 1 := by positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  simp only [linearCoeff, Nat.cast_one, mul_one]
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  apply (div_lt_iff₀ hden).2
  apply mul_lt_mul_of_pos_left _ Real.pi_pos
  exact_mod_cast (show k < N + 1 by omega)

private theorem bonding_signs (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N) :
    (conrotBonding N k ↔ mirrorParity k < 0) ∧ (disrotBonding N k ↔ 0 < mirrorParity k) := by
  obtain ⟨hl, hr⟩ := endpoint_signs N k hN hk hkN
  simp [conrotBonding, disrotBonding, hr, mul_pos_iff_of_pos_left hl,
    mul_neg_iff, hl, hl.not_gt, mul_pos_iff_of_pos_right hl]

theorem wh_thermal (n : ℕ) (hn : 1 ≤ n) :
    conrotBonding (4 * n) (2 * n) ∧ disrotBonding (4 * n + 2) (2 * n + 1) := by
  apply And.intro
  · apply (bonding_signs _ _ (by omega) (by omega) (by omega)).1.mpr
    norm_num [mirrorParity, pow_succ, pow_mul]
  · apply (bonding_signs _ _ (by omega) (by omega) (by omega)).2.mpr
    norm_num [mirrorParity, pow_succ, pow_mul]

theorem wh_photochemical (n : ℕ) (hn : 1 ≤ n) :
    disrotBonding (4 * n) (2 * n + 1) ∧ conrotBonding (4 * n + 2) (2 * n + 2) := by
  apply And.intro
  · apply (bonding_signs _ _ (by omega) (by omega) (by omega)).2.mpr
    norm_num [mirrorParity, pow_succ, pow_mul]
  · apply (bonding_signs _ _ (by omega) (by omega) (by omega)).1.mpr
    norm_num [mirrorParity, pow_succ, pow_mul]

theorem wh_dichotomy (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N) :
    conrotBonding N k ↔ ¬ disrotBonding N k := by
  obtain ⟨hc, hd⟩ := bonding_signs N k hN hk hkN
  rw [hc, hd, not_lt]
  exact lt_iff_le_and_ne.trans (by simp [mirrorParity])

end ChemPaperLib.OrganicAndInorganic.AromaticityAndPericyclic
