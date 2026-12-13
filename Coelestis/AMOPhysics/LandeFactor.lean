import PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinOrbit
import PhyslibAlpha.QuantumMechanics.AngularMomentum.ProjectionTheorem
import Coelestis.NuclearPhysics.SchmidtLines

/-!
# AM-01 · Landé g-factor from the projection theorem

**Theory.** In an `LS`-coupled atomic level the orbital and spin angular momenta `L` and `S` add
to `J = L + S`, and the magnetic moment is `μ = −(μ_B/ħ)(g_L L + g_S S)` with `g_L = 1`,
`g_S = 2`. Within one multiplet of fixed `J`, `L` and `S` the projection theorem (a consequence of
Wigner–Eckart, SY-05) says that the compression of the vector operator `μ` is a multiple of `J`:
`⟨J m'|μ|J m⟩ = (⟨μ·J⟩/J(J+1)) ⟨J m'|J|J m⟩`. Because `[L_i, S_j] = 0`,
`L·J = (J² + L² − S²)/2` and `S·J = (J² + S² − L²)/2`, so on the multiplet `μ·J` is the scalar
`[g_L(J(J+1) − S(S+1) + L(L+1)) + g_S(J(J+1) + S(S+1) − L(L+1))]/2` and the constant is the
Landé factor
`g_J = g_L [J(J+1) − S(S+1) + L(L+1)]/(2J(J+1)) + g_S [J(J+1) + S(S+1) − L(L+1)]/(2J(J+1))`,
which for `g_L = 1`, `g_S = 2` is `g_J = 1 + [J(J+1) + S(S+1) − L(L+1)]/(2J(J+1))`.

**Setting.** Catalogue setting finite-dim; the algebra itself needs no dimension hypothesis.
`L` is an angular momentum on a complex vector space `V` and `S` one on `W`, both Physlib
`AngularMomentumRepresentation`s (three operators with `[J_x, J_y] = i J_z` and cyclic). They act
on `V ⊗ W` as `L_i ⊗ 1` and `1 ⊗ S_i`, so `[L_i, S_j] = 0` holds by construction, and the total
angular momentum is Physlib's `tensor`, `J_i = L_i ⊗ 1 + 1 ⊗ S_i`. Units `ħ = 1`.
* `orbital_dot_total`, `spin_dot_total`, `magMoment_dot_total`: the operator identities for
  `L·J`, `S·J` and `μ·J` on all of `V ⊗ W` (no hypotheses).
* `lande_g_of_projection`: the multiplet is a submodule `M ≠ ⊥`, invariant under each `J_i`, on
  which `J²`, `L²`, `S²` act as the scalars `J(J+1)`, `L(L+1)`, `S(S+1)` (real `J, L, S`) with
  `J(J+1) ≠ 0`. The projection theorem is an explicit hypothesis `hProj`: for a linear map `π`
  that is the identity on `M` (the projector onto the multiplet, or any other such map),
  `π μ_i ψ = g J_i ψ` for every `ψ ∈ M` and `i`. Conclusion: `g = g_J`.
* `zeeman_of_projection`: then `π μ_z ψ = g_J m ψ` for `ψ ∈ M` with `J_z ψ = m ψ`.
* `landeGFactor_electron` and the values `S = 0 ⇒ g_J = 1`, `L = 0 ⇒ g_J = 2`,
  `²P_{1/2}: 2/3`, `²P_{3/2}: 4/3`.
* `landeG_eq_landeGFactor`: NP-08's spin-½ `landeG` is `landeGFactor` at `S = 1/2`.
* `vectorDotJ_sl2Operator`, `projection_theorem_scalar`: on Physlib's spin-`j` multiplet
  `V(2j)`, every vector operator is `T = c • J` (Physlib's operator-level projection theorem) and
  the scalar is `c = ⟨T·J⟩/(j(j+1))`: `T·J = c j(j+1)`.

**Not covered here.** The two parts of the projection theorem are not joined: `hProj` in
`lande_g_of_projection` is not derived from Physlib's `IsTensorOperator.exists_eq_smul_sl2Operator`,
because that would need an identification of the multiplet `M ⊂ V ⊗ W` with Physlib's `V(2J)` and a
proof that the compressed `μ` is a tensor operator there. Also not covered: quantization of
`J, L, S` (they are arbitrary reals subject to the hypotheses), the existence of such a multiplet,
the anomalous moment `g_S ≈ 2.0023`, `jj` coupling, hyperfine structure, and the Paschen–Back
regime where the field mixes multiplets.

**Proof sketch.**
* `L·J = L² + L·S` and Physlib's `Jsq_tensor` (`J² = L² + S² + 2 L·S`) give the operator
  identities; they are checked on pure tensors (`TensorProduct.ext'`) and closed by `module`.
* For a nonzero `ψ ∈ M`, compute `π (μ·J ψ)` twice: by `hProj` and `J`-invariance of `M` it is
  `g Σ_i J_i J_i ψ = g J(J+1) ψ`; by `magMoment_dot_total` and the scalar actions it is
  `[g_L(…) + g_S(…)]/2 · ψ`. Cancelling `ψ` and dividing by `2J(J+1)` gives `g = g_J`.
* The numerical values are `field_simp`/`norm_num`; agreement with NP-08 is `ring`.
* `projection_theorem_scalar`: Physlib gives `T = c • sl2Operator n`; `vectorDotJ` is linear in `T`
  and `vectorDotJ (sl2Operator n) = J²` using `E F = F E + H`; then Physlib's `Jsq_standard`.

Catalogue id: AM-01.
-/

namespace Coelestis.AMOPhysics

open scoped TensorProduct
open PhyslibAlpha.Sl2 PhyslibAlpha.Sl2.AngularMomentumRepresentation

noncomputable section

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The three Cartesian components `(J_x, J_y, J_z)` of an angular momentum, indexed by `Fin 3`. -/
def angComp (ρ : AngularMomentumRepresentation V) : Fin 3 → Module.End ℂ V :=
  ![ρ.Jx, ρ.Jy, ρ.Jz]

/-- The orbital angular momentum `L_i ⊗ 1` acting on the coupled space `V ⊗ W`. -/
def orbitalOp (ρL : AngularMomentumRepresentation V) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (i : Fin 3) : Module.End ℂ (V ⊗[ℂ] W) :=
  (angComp ρL i).rTensor W

/-- The spin angular momentum `1 ⊗ S_i` acting on the coupled space `V ⊗ W`. -/
def spinOp (V : Type*) [AddCommGroup V] [Module ℂ V] (ρS : AngularMomentumRepresentation W)
    (i : Fin 3) : Module.End ℂ (V ⊗[ℂ] W) :=
  (angComp ρS i).lTensor V

/-- The total angular momentum `J_i = L_i ⊗ 1 + 1 ⊗ S_i` (Physlib's `tensor`). -/
def totalOp (ρL : AngularMomentumRepresentation V) (ρS : AngularMomentumRepresentation W)
    (i : Fin 3) : Module.End ℂ (V ⊗[ℂ] W) :=
  angComp (tensor ρL ρS) i

/-- The magnetic-moment operator `μ_i = g_L L_i + g_S S_i`; the physical moment is
`−(μ_B/ħ) μ`. -/
def magMoment (gL gS : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) (i : Fin 3) : Module.End ℂ (V ⊗[ℂ] W) :=
  (gL : ℂ) • orbitalOp ρL W i + (gS : ℂ) • spinOp V ρS i

/-- The scalar product `A · J = Σ_i A_i J_i` of a vector of operators with the total angular
momentum. -/
def dotTotal (A : Fin 3 → Module.End ℂ (V ⊗[ℂ] W)) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) : Module.End ℂ (V ⊗[ℂ] W) :=
  ∑ i, A i * totalOp ρL ρS i

/-- **`L · J = (J² + L² − S²)/2`** as an operator identity on `V ⊗ W`. -/
theorem orbital_dot_total (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) :
    (2 : ℂ) • dotTotal (orbitalOp ρL W) ρL ρS =
      (tensor ρL ρS).Jsq + ρL.Jsq.rTensor W - ρS.Jsq.lTensor V := by
  rw [Jsq_tensor]
  refine TensorProduct.ext' fun x y => ?_
  simp only [dotTotal, orbitalOp, totalOp, angComp, tensor, Fin.sum_univ_three, Jsq, dot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, diagEnd_tmul, map_add, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.map_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add]
  module

/-- **`S · J = (J² + S² − L²)/2`** as an operator identity on `V ⊗ W`. -/
theorem spin_dot_total (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) :
    (2 : ℂ) • dotTotal (spinOp V ρS) ρL ρS =
      (tensor ρL ρS).Jsq + ρS.Jsq.lTensor V - ρL.Jsq.rTensor W := by
  rw [Jsq_tensor]
  refine TensorProduct.ext' fun x y => ?_
  simp only [dotTotal, spinOp, totalOp, angComp, tensor, Fin.sum_univ_three, Jsq, dot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, diagEnd_tmul, map_add, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.map_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_add]
  module


/-- **`μ · J`** for `μ = g_L L + g_S S`:
`2 μ · J = g_L (J² + L² − S²) + g_S (J² + S² − L²)`. -/
theorem magMoment_dot_total (gL gS : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) :
    (2 : ℂ) • dotTotal (magMoment gL gS ρL ρS) ρL ρS =
      (gL : ℂ) • ((tensor ρL ρS).Jsq + ρL.Jsq.rTensor W - ρS.Jsq.lTensor V) +
        (gS : ℂ) • ((tensor ρL ρS).Jsq + ρS.Jsq.lTensor V - ρL.Jsq.rTensor W) := by
  have hlin : dotTotal (magMoment gL gS ρL ρS) ρL ρS =
      (gL : ℂ) • dotTotal (orbitalOp ρL W) ρL ρS + (gS : ℂ) • dotTotal (spinOp V ρS) ρL ρS := by
    simp only [dotTotal, magMoment, add_mul, smul_mul_assoc, Finset.sum_add_distrib,
      Finset.smul_sum]
  rw [← orbital_dot_total, ← spin_dot_total, hlin, smul_add, smul_comm (2 : ℂ) (gL : ℂ),
    smul_comm (2 : ℂ) (gS : ℂ)]

/-- The Landé factor
`g_J = g_L [J(J+1) − S(S+1) + L(L+1)]/(2J(J+1)) + g_S [J(J+1) + S(S+1) − L(L+1)]/(2J(J+1))`,
with arguments `g_L g_S J L S`. (Lean's division by zero gives `0` when `J(J+1) = 0`.) -/
def landeGFactor (gL gS j l s : ℝ) : ℝ :=
  (gL * (j * (j + 1) - s * (s + 1) + l * (l + 1)) +
      gS * (j * (j + 1) + s * (s + 1) - l * (l + 1))) / (2 * j * (j + 1))

/-- **Landé `g`-factor from the projection theorem.** Let `M` be a nonzero multiplet of the coupled
space, invariant under `J`, on which `J²`, `L²`, `S²` act as `J(J+1)`, `L(L+1)`, `S(S+1)` with
`J(J+1) ≠ 0`. Let `π` be any linear map that is the identity on `M` (for instance the projector
onto `M`). If the compression of `μ = g_L L + g_S S` to `M` is a multiple of `J`,
`π μ_i ψ = g J_i ψ` for `ψ ∈ M` (the projection theorem, taken as hypothesis `hProj`), then the
constant is the Landé factor, `g = g_J`. -/
theorem lande_g_of_projection (gL gS j l s : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) (M : Submodule ℂ (V ⊗[ℂ] W))
    (hJsq : ∀ ψ ∈ M, (tensor ρL ρS).Jsq ψ = ((j * (j + 1) : ℝ) : ℂ) • ψ)
    (hLsq : ∀ ψ ∈ M, ρL.Jsq.rTensor W ψ = ((l * (l + 1) : ℝ) : ℂ) • ψ)
    (hSsq : ∀ ψ ∈ M, ρS.Jsq.lTensor V ψ = ((s * (s + 1) : ℝ) : ℂ) • ψ)
    (hInv : ∀ i, ∀ ψ ∈ M, totalOp ρL ρS i ψ ∈ M) (hNe : M ≠ ⊥) (hj : j * (j + 1) ≠ 0)
    (π : Module.End ℂ (V ⊗[ℂ] W)) (hπ : ∀ ψ ∈ M, π ψ = ψ) (g : ℂ)
    (hProj : ∀ i, ∀ ψ ∈ M, π (magMoment gL gS ρL ρS i ψ) = g • totalOp ρL ρS i ψ) :
    g = (landeGFactor gL gS j l s : ℂ) := by
  obtain ⟨ψ, hψM, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNe
  have hsq : (tensor ρL ρS).Jsq ψ = ∑ i, totalOp ρL ρS i (totalOp ρL ρS i ψ) := by
    simp [Jsq, totalOp, angComp, Fin.sum_univ_three, add_assoc]
  have h1 : π (dotTotal (magMoment gL gS ρL ρS) ρL ρS ψ) =
      (g * ((j * (j + 1) : ℝ) : ℂ)) • ψ := by
    rw [dotTotal, LinearMap.sum_apply, map_sum]
    simp only [mul_apply_eq_comp]
    rw [Finset.sum_congr rfl fun i _ => hProj i _ (hInv i ψ hψM), ← Finset.smul_sum, ← hsq,
      hJsq ψ hψM, smul_smul]
  have h2 := congrArg (fun A : Module.End ℂ (V ⊗[ℂ] W) => π (A ψ))
    (magMoment_dot_total gL gS ρL ρS)
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, map_smul, h1,
    hJsq ψ hψM, hLsq ψ hψM, hSsq ψ hψM, hπ ψ hψM, smul_smul, ← sub_smul,
    ← add_smul] at h2
  have h3 := smul_left_injective ℂ hψ0 h2
  rw [landeGFactor]
  have hj' : ((j * (j + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hj
  push_cast at h3 hj' ⊢
  rw [eq_div_iff (by rw [mul_assoc]; exact mul_ne_zero two_ne_zero hj')]
  linear_combination h3

/-- **Zeeman matrix elements.** Under the hypotheses of `lande_g_of_projection`, a state `ψ ∈ M`
with `J_z ψ = m ψ` satisfies `π μ_z ψ = g_J m ψ`, i.e. `⟨J m|μ_z|J m⟩ = g_J m`. -/
theorem zeeman_of_projection (gL gS j l s : ℝ) (ρL : AngularMomentumRepresentation V)
    (ρS : AngularMomentumRepresentation W) (M : Submodule ℂ (V ⊗[ℂ] W))
    (hJsq : ∀ ψ ∈ M, (tensor ρL ρS).Jsq ψ = ((j * (j + 1) : ℝ) : ℂ) • ψ)
    (hLsq : ∀ ψ ∈ M, ρL.Jsq.rTensor W ψ = ((l * (l + 1) : ℝ) : ℂ) • ψ)
    (hSsq : ∀ ψ ∈ M, ρS.Jsq.lTensor V ψ = ((s * (s + 1) : ℝ) : ℂ) • ψ)
    (hInv : ∀ i, ∀ ψ ∈ M, totalOp ρL ρS i ψ ∈ M) (hj : j * (j + 1) ≠ 0)
    (π : Module.End ℂ (V ⊗[ℂ] W)) (hπ : ∀ ψ ∈ M, π ψ = ψ) (g : ℂ)
    (hProj : ∀ i, ∀ ψ ∈ M, π (magMoment gL gS ρL ρS i ψ) = g • totalOp ρL ρS i ψ)
    (m : ℝ) (ψ : V ⊗[ℂ] W) (hψM : ψ ∈ M) (hm : (tensor ρL ρS).Jz ψ = (m : ℂ) • ψ) :
    π (magMoment gL gS ρL ρS 2 ψ) = ((landeGFactor gL gS j l s * m : ℝ) : ℂ) • ψ := by
  by_cases hψ0 : ψ = 0
  · simp [hψ0]
  have hNe : M ≠ ⊥ := fun h => hψ0 (by simpa [h] using hψM)
  rw [hProj 2 ψ hψM, lande_g_of_projection gL gS j l s ρL ρS M hJsq hLsq hSsq hInv hNe hj π hπ g
    hProj]
  simp only [totalOp, angComp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [hm, smul_smul]
  push_cast
  rfl

/-- With `g_L = 1`, `g_S = 2`:
`g_J = 1 + [J(J+1) + S(S+1) − L(L+1)]/(2J(J+1))`. -/
theorem landeGFactor_electron (j l s : ℝ) (hj : j * (j + 1) ≠ 0) :
    landeGFactor 1 2 j l s =
      1 + (j * (j + 1) + s * (s + 1) - l * (l + 1)) / (2 * j * (j + 1)) := by
  have hj2 : 2 * j * (j + 1) ≠ 0 := by
    rw [mul_assoc]; exact mul_ne_zero two_ne_zero hj
  rw [landeGFactor, one_add_div hj2]
  congr 1
  ring

/-- `S = 0` (so `J = L`): `g_J = 1`. -/
theorem landeGFactor_spinless (j : ℝ) (hj : j * (j + 1) ≠ 0) : landeGFactor 1 2 j j 0 = 1 := by
  rw [landeGFactor_electron j j 0 hj]
  have hj2 : 2 * j * (j + 1) ≠ 0 := by
    rw [mul_assoc]; exact mul_ne_zero two_ne_zero hj
  field_simp
  ring

/-- `L = 0` (so `J = S`): `g_J = 2`. -/
theorem landeGFactor_orbitless (j : ℝ) (hj : j * (j + 1) ≠ 0) : landeGFactor 1 2 j 0 j = 2 := by
  rw [landeGFactor_electron j 0 j hj]
  have hj2 : 2 * j * (j + 1) ≠ 0 := by
    rw [mul_assoc]; exact mul_ne_zero two_ne_zero hj
  rw [show j * (j + 1) + j * (j + 1) - 0 * (0 + 1) = 2 * j * (j + 1) by ring, div_self hj2]
  norm_num

/-- `²P_{1/2}` (`L = 1`, `S = 1/2`, `J = 1/2`): `g_J = 2/3`. -/
theorem landeGFactor_2P_half : landeGFactor 1 2 (1 / 2) 1 (1 / 2) = 2 / 3 := by
  norm_num [landeGFactor]

/-- `²P_{3/2}` (`L = 1`, `S = 1/2`, `J = 3/2`): `g_J = 4/3`. -/
theorem landeGFactor_2P_three_halves : landeGFactor 1 2 (3 / 2) 1 (1 / 2) = 4 / 3 := by
  norm_num [landeGFactor]

/-- **Agreement with NP-08.** The spin-½ Landé factor `landeG g_l g_s l j` of
`Coelestis.NuclearPhysics` (Schmidt lines) is `landeGFactor` at `S = 1/2`. -/
theorem landeG_eq_landeGFactor (gl gs l j : ℝ) :
    Coelestis.NuclearPhysics.landeG gl gs l j = landeGFactor gl gs j l (1 / 2) := by
  unfold Coelestis.NuclearPhysics.landeG landeGFactor
  congr 1
  ring

open StandardSl2Module in
/-- For an operator-valued map `T` on `V(n)` written in Physlib's spherical basis
(`T v₀ = T₊`, `T v₁ = −2 T_z`, `T v₂ = −2 T₋`, the convention of `sl2Operator`), the scalar
product `T · J = (T₊ J₋ + T₋ J₊)/2 + T_z J_z`. -/
def vectorDotJ {n : ℕ}
    (T : StandardSl2Module ℂ 2 →ₗ[ℂ] StandardSl2Module ℂ n →ₗ[ℂ] StandardSl2Module ℂ n) :
    Module.End ℂ (StandardSl2Module ℂ n) :=
  (1 / 2 : ℂ) • (T (vNat 2 0) * ρF) - (1 / 4 : ℂ) • (T (vNat 2 1) * ρH) -
    (1 / 4 : ℂ) • (T (vNat 2 2) * ρE)

/-- The normalisation check: `J · J = J²` for `T = sl2Operator n`, the angular momentum itself. -/
theorem vectorDotJ_sl2Operator (n : ℕ) :
    vectorDotJ (sl2Operator (K := ℂ) n) = (standard n).Jsq := by
  rw [vectorDotJ, sl2Operator_vNat_zero, sl2Operator_vNat_one, sl2Operator_vNat_two, Jsq,
    Jsq_eq_Jp_mul_Jm, standard_Jp, standard_Jm, standard_Jz]
  have h := ρE_mul_ρF' (K := ℂ) (n := n)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h]
  module

/-- **Projection theorem with its scalar.** Every vector operator `T` on the spin-`j` multiplet
`V(2j)` (`n = 2j`) is `c • J` (Physlib's `IsTensorOperator.exists_eq_smul_sl2Operator`), and
`T · J = c j(j+1)`, i.e. `c = ⟨T · J⟩/(j(j+1))`. -/
theorem projection_theorem_scalar {n : ℕ}
    {T : StandardSl2Module ℂ 2 →ₗ[ℂ] StandardSl2Module ℂ n →ₗ[ℂ] StandardSl2Module ℂ n}
    (hT : IsTensorOperator T) :
    ∃ c : ℂ, T = c • sl2Operator n ∧
      vectorDotJ T = (c * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1))) • 1 := by
  obtain ⟨c, rfl⟩ := hT.exists_eq_smul_sl2Operator
  refine ⟨c, rfl, ?_⟩
  have hlin : vectorDotJ (c • sl2Operator (K := ℂ) n) =
      c • vectorDotJ (sl2Operator (K := ℂ) n) := by
    simp only [vectorDotJ, LinearMap.smul_apply, smul_mul_assoc, smul_sub, smul_comm c]
  rw [hlin, vectorDotJ_sl2Operator, Jsq_standard, smul_smul]

end

end Coelestis.AMOPhysics
