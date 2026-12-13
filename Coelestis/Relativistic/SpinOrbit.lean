import QM.AngularMomentum.CGSeries

/-!
# RQ-06 · Spin–orbit coupling and the fine-structure splitting `j = l ± ½`

**Theory.** On the product `V_l ⊗ V_{1/2}` of an orbital multiplet and a spin-½ doublet, the
spin–orbit operator `L·S = ½(L₊S₋ + L₋S₊) + L_z S_z` is diagonal in the coupled basis
`|j, m⟩`: it equals `l/2` on the multiplet `j = l + ½` and `−(l + 1)/2` on `j = l − ½`. The
spin–orbit Hamiltonian `H_so = ξ · L·S` with coupling constant `ξ` therefore splits the level
into two fine-structure components with energies `ξ l/2` and `−ξ(l + 1)/2`, with signed upper-minus-lower difference `ξ(2l + 1)/2`. For real `ξ` the physical
level separation is its absolute value; when `ξ = 0` the two levels coincide.

**Setting.** A field `K` of characteristic zero. As in lean_dft, `n = 2l` counts twice the
orbital angular momentum, so half-integer `l` is allowed; `n ≥ 1`, i.e. `l ≥ ½`, so that the
multiplet `j = l − ½` exists. The product space is `Fin (n + 1) × Fin 2 → K`, with `L` acting on
the first index and `S` on the second. The coupling constant `ξ ∈ K` is a fixed number.
The coupled states are lean_dft's ladders `(J₋)ᵏ |hw_p⟩` of the highest weights `hw_p`
(`p = 0` gives `j = l + ½`, `p = 1` gives `j = l − ½`). lean_dft uses unnormalised ladder
matrices and unnormalised ladder vectors; eigenvalues do not depend on that normalisation.

**Provenance.** The core eigenvalue theorem is lean_dft's `QM.AngularMomentum.spin_orbit`
(vendor/lean_dft/QM/AngularMomentum/CGSeries.lean), and the basis property is lean_dft's
`QM.AngularMomentum.cg_series`. This file only derives the fine-structure gap and corollaries:
the eigenvalue equations on whole multiplets (spans of ladder vectors), the gap, the
multiplicities `n + 2 = 2l + 2` and `n = 2l` of the two components, and the quadratic relation
`(L·S − l/2)(L·S + (l + 1)/2) = 0`.

**Not covered here.** The radial factor `ξ(r) = (1/(2m²c²r)) dV/dr` and its radial expectation
value, the Thomas precession factor ½, the derivation of `H_so` from the Dirac equation
(Foldy–Wouthuysen or Pauli reduction), and coupling to more than one spin.

**Proof sketch.** Each ladder vector is an eigenvector of `L·S` by `spin_orbit`; eigenspaces are
submodules, so whole spans are eigenvectors, and multiplying by `ξ` scales the eigenvalue. The
gap is ring arithmetic. Multiplicities: the ladder vectors are linearly independent by
`cg_series`, and their ladders stop by the stopping clause of `cg_series`. The quadratic
relation holds on each basis vector of `cg_series`, hence everywhere.

Catalogue id: RQ-06.
-/

namespace Coelestis.Relativistic

open Module QM.AngularMomentum

variable {K : Type*} [Field K] [CharZero K]

/-- The spin–orbit operator `L·S` on `V_l ⊗ V_{1/2}` with `n = 2l`, built from lean_dft's
`spinOrbit` with `L` on the first index and `S` on the second. -/
def spinOrbitLS (n : ℕ) : End K (Fin (n + 1) × Fin 2 → K) :=
  spinOrbit (onFst (spinSp n)) (onFst (spinSm n)) (onFst (spinSz n))
    (onSnd (spinSp 1)) (onSnd (spinSm 1)) (onSnd (spinSz 1))

/-- The spin–orbit Hamiltonian `H_so = ξ · L·S` with coupling constant `ξ`. -/
def spinOrbitHamiltonian (ξ : K) (n : ℕ) : End K (Fin (n + 1) × Fin 2 → K) :=
  ξ • spinOrbitLS n

/-- The coupled state `(J₋)ᵏ |hw_p⟩` (unnormalised): `p = 0` is the multiplet `j = l + ½`,
`p = 1` is `j = l − ½`. -/
def coupledVec (n p k : ℕ) : Fin (n + 1) × Fin 2 → K :=
  (isSU2_pair (K := K) n 1).ladder (hw n 1 p) k

/-- The fine-structure level `ξ l/2 = ξ n/4` of the multiplet `j = l + ½`. -/
def upperLevel (ξ : K) (n : ℕ) : K := ξ * ((n : K) / 4)

/-- The fine-structure level `−ξ(l + 1)/2 = −ξ(n/2 + 1)/2` of the multiplet `j = l − ½`. -/
def lowerLevel (ξ : K) (n : ℕ) : K := ξ * (-((n : K) / 2 + 1) / 2)

lemma spinOrbitHamiltonian_coupledVec {n : ℕ} (hn : 1 ≤ n) (ξ : K) {p : ℕ} (hp : p ≤ 1)
    (k : ℕ) :
    spinOrbitHamiltonian ξ n (coupledVec n p k) =
      (ξ * (if p = 0 then (n : K) / 4 else -((n : K) / 2 + 1) / 2)) • coupledVec n p k := by
  simp only [spinOrbitHamiltonian, LinearMap.smul_apply, spinOrbitLS, coupledVec,
    spin_orbit (K := K) hn hp k, smul_smul]

/-- **Fine-structure splitting.** Let `l = n/2 ≥ ½`. Every vector `v` of the multiplet
`j = l + ½` (the span of the `p = 0` ladder) satisfies `H_so v = ξ l/2 · v`, every vector `w` of
the multiplet `j = l − ½` (the span of the `p = 1` ladder) satisfies `H_so w = −ξ(l + 1)/2 · w`,
and the signed upper-minus-lower level difference is `ξ(2l + 1)/2 = ξ(n + 1)/2`. -/
theorem fineStructure_splitting {n : ℕ} (hn : 1 ≤ n) (ξ : K)
    {v w : Fin (n + 1) × Fin 2 → K}
    (hv : v ∈ Submodule.span K (Set.range (coupledVec (K := K) n 0)))
    (hw : w ∈ Submodule.span K (Set.range (coupledVec (K := K) n 1))) :
    spinOrbitHamiltonian ξ n v = upperLevel ξ n • v ∧
      spinOrbitHamiltonian ξ n w = lowerLevel ξ n • w ∧
      upperLevel ξ n - lowerLevel ξ n = ξ * ((n : K) + 1) / 2 := by
  have hspan : ∀ {p : ℕ}, p ≤ 1 → ∀ {u : Fin (n + 1) × Fin 2 → K},
      u ∈ Submodule.span K (Set.range (coupledVec (K := K) n p)) →
      spinOrbitHamiltonian ξ n u =
        (ξ * (if p = 0 then (n : K) / 4 else -((n : K) / 2 + 1) / 2)) • u := by
    intro p hp u hu
    have hle : Submodule.span K (Set.range (coupledVec (K := K) n p)) ≤
        (spinOrbitHamiltonian ξ n).eigenspace
          (ξ * (if p = 0 then (n : K) / 4 else -((n : K) / 2 + 1) / 2)) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (spinOrbitHamiltonian_coupledVec hn ξ hp k)
    exact Module.End.mem_eigenspace_iff.mp (hle hu)
  refine ⟨?_, ?_, ?_⟩
  · simpa [upperLevel] using hspan (p := 0) (by norm_num) hv
  · simpa [lowerLevel] using hspan (p := 1) (le_refl 1) hw
  · simp only [upperLevel, lowerLevel]; ring

/-- **Multiplicities.** For `l = n/2 ≥ ½` the multiplet `j = l + ½` has the `n + 2 = 2l + 2`
linearly independent ladder vectors `k < n + 2` and its ladder stops at `k = n + 2`; the multiplet
`j = l − ½` has the `n = 2l` linearly independent vectors `k < n` and stops at `k = n`. -/
theorem fineStructure_multiplicity {n : ℕ} (hn : 1 ≤ n) :
    LinearIndependent K (fun k : Fin (n + 2) => coupledVec (K := K) n 0 k) ∧
      coupledVec (K := K) n 0 (n + 2) = 0 ∧
      LinearIndependent K (fun k : Fin n => coupledVec (K := K) n 1 k) ∧
      coupledVec (K := K) n 1 n = 0 := by
  obtain ⟨hstop, hli, -⟩ := cg_series (K := K) n 1
  have hmin : min n 1 = 1 := min_eq_right hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · let f : Fin (n + 2) → CGIdx n 1 := fun k => ⟨⟨0, by omega⟩, ⟨k, by simp; omega⟩⟩
    have hf : Function.Injective f := by
      intro a b hab
      exact Fin.ext (congrArg (fun i : CGIdx n 1 => (i.2 : ℕ)) hab)
    exact hli.comp f hf
  · have := (hstop 0 (Nat.zero_le _)).2.2.2
    simpa [coupledVec] using this
  · let f : Fin n → CGIdx n 1 := fun k => ⟨⟨1, by omega⟩, ⟨k, by omega⟩⟩
    have hf : Function.Injective f := by
      intro a b hab
      exact Fin.ext (congrArg (fun i : CGIdx n 1 => (i.2 : ℕ)) hab)
    exact hli.comp f hf
  · have := (hstop 1 (by omega)).2.2.2
    have hidx : n + 1 - 2 * 1 + 1 = n := by omega
    rw [hidx] at this
    exact this

/-- **Quadratic relation.** For `l = n/2 ≥ ½`, `L·S` satisfies
`(L·S − l/2)(L·S + (l + 1)/2) = 0` on all of `V_l ⊗ V_{1/2}`: its only eigenvalues are the two
fine-structure values and it is diagonalisable. -/
theorem spinOrbit_quadratic {n : ℕ} (hn : 1 ≤ n) :
    (spinOrbitLS (K := K) n - ((n : K) / 4) • 1) *
        (spinOrbitLS (K := K) n + (((n : K) / 2 + 1) / 2) • 1) = 0 := by
  obtain ⟨-, -, hspan⟩ := cg_series (K := K) n 1
  refine LinearMap.ext_on_range hspan fun i => ?_
  obtain ⟨⟨p, hp⟩, k⟩ := i
  have hp1 : p ≤ 1 := by have := Nat.lt_succ_iff.mp hp; omega
  have hLS : spinOrbitLS (K := K) n (coupledVec n p k) =
      (if p = 0 then (n : K) / 4 else -((n : K) / 2 + 1) / 2) • coupledVec n p k :=
    spin_orbit (K := K) hn hp1 k
  change ((spinOrbitLS (K := K) n - ((n : K) / 4) • 1) *
      (spinOrbitLS (K := K) n + (((n : K) / 2 + 1) / 2) • 1)) (coupledVec n p k) = 0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1 with rfl | rfl
  · simp only [↓reduceIte] at hLS
    rw [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      hLS, ← add_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      hLS, sub_self, smul_zero]
  · simp only [one_ne_zero, ↓reduceIte] at hLS
    rw [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      hLS, ← add_smul]
    have hzero : -((n : K) / 2 + 1) / 2 + ((n : K) / 2 + 1) / 2 = 0 := by ring
    rw [hzero, zero_smul, map_zero]

end Coelestis.Relativistic
