import Conjectures.CatalysisHopfERK.ERK.ODE

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics Matrix
noncomputable section

/-- The rebinding rate may vanish. All other rates are strictly positive. -/
structure Admissible (k : Rates (Fin 18)) : Prop where
  on_nonneg : 0 ≤ k 4
  other_pos : ∀ i, i ≠ 4 → 0 < k i

theorem full_admissible {k : Rates (Fin 18)} (hk : PosRates k) : Admissible k :=
  ⟨(hk 4).le,fun i _ => hk i⟩

theorem extend_admissible {k : Rates (Fin 17)} (hk : PosRates k) : Admissible (extendRates k) := by
  constructor
  · change (0 : ℝ) ≤ 0
    rfl
  · intro i hi
    fin_cases i <;> simp [extendRates] at hi ⊢ <;> apply hk

/-- Positive effective rate constants, with `a8` allowed to vanish. -/
structure Parameters where
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  a4 : ℝ
  a5 : ℝ
  a6 : ℝ
  a7 : ℝ
  a8 : ℝ
  a9 : ℝ
  a10 : ℝ
  a11 : ℝ
  a12 : ℝ
  a13 : ℝ

def effective (k : Rates (Fin 18)) : Parameters :=
  ⟨k 9 / k 3, k 14 / k 9, k 8 / k 9, k 17 / k 3, k 2 / k 3,
   k 10 / k 14, k 11 / k 14, k 4 / k 17, k 5 / k 17,
   k 0 / (k 1+k 2), k 13 / (k 12+k 14), k 6 / (k 7+k 8), k 15 / (k 16+k 17)⟩

structure Parameters.Valid (a : Parameters) : Prop where
  h1 : 0 < a.a1
  h2 : 0 < a.a2
  h3 : 0 < a.a3
  h4 : 0 < a.a4
  h5 : 0 < a.a5
  h6 : 0 < a.a6
  h7 : 0 < a.a7
  h8 : 0 ≤ a.a8
  h9 : 0 < a.a9
  h10 : 0 < a.a10
  h11 : 0 < a.a11
  h12 : 0 < a.a12
  h13 : 0 < a.a13

theorem effective_valid {k : Rates (Fin 18)} (hk : Admissible k) : (effective k).Valid := by
  have pos (i : Fin 18) (h : i ≠ 4 := by decide) := hk.other_pos i h
  constructor <;> dsimp [effective] <;>
    first | exact div_pos (pos _) (pos _) | exact div_nonneg hk.on_nonneg (pos _).le |
      exact div_pos (pos _) (add_pos (pos _) (pos _))

structure KineticRelations (a : Parameters) (x : State) : Prop where
  phosphBind : a.a12*x 2*x 11 = x 3
  phosphFlow : a.a3*x 3 = x 4+a.a2*x 7
  sidePhosphBind : a.a13*x 2*x 8 = x 5
  kinaseFlow : a.a5*x 10 = a.a4*x 5+x 6
  sideKinaseBind : a.a11*x 1*x 9 = x 7
  kinaseOff : a.a9*x 6 = a.a8*x 1*x 8+x 5
  phosphOff : a.a7*x 4 = a.a6*x 2*x 9+x 7
  kinaseBind : a.a10*x 0*x 1 = x 10
  catBalance : x 6 = a.a1*x 4

theorem kineticRelations_of_ODE {k : Rates (Fin 18)} {x : State} (hk : Admissible k)
    (h : paperODE k x = 0) : KineticRelations (effective k) x := by
  have e (i : Fin 12) := congrFun h i
  have e0 := e 0
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  have e7 := e 7
  have e8 := e 8
  have e9 := e 9
  have e10 := e 10
  dsimp [paperODE] at e0 e3 e4 e5 e6 e7 e8 e9 e10
  have pos (i : Fin 18) (hi : i ≠ 4 := by decide) := hk.other_pos i hi
  have k3 := (pos 3).ne'
  have k9 := (pos 9).ne'
  have k14 := (pos 14).ne'
  have k17 := (pos 17).ne'
  have k78 := (add_pos (pos 7) (pos 8)).ne'
  have k1617 := (add_pos (pos 16) (pos 17)).ne'
  have k1214 := (add_pos (pos 12) (pos 14)).ne'
  have k12 := (add_pos (pos 1) (pos 2)).ne'
  constructor <;> dsimp [effective] <;> field_simp <;> linarith only [e0,e3,e4,e5,e6,e7,e8,e9,e10]

namespace Parameters

def r6 (a : Parameters) (u : ℝ) := a.a1*a.a9 / (1+a.a8*u/a.a13)
def r8 (a : Parameters) (u : ℝ) := a.a7*u / (a.a6/a.a11+u)
def r4 (a : Parameters) (u : ℝ) := (1+a.a2*a.r8 u)/a.a3
def r11 (a : Parameters) (u : ℝ) := (a.a1+a.a4*a.r6 u)/a.a5
def A (a : Parameters) (u : ℝ) := a.a1+a.r8 u+a.r11 u
def B (a : Parameters) (u : ℝ) := 1+a.r4 u+a.r6 u
def H (a : Parameters) (u : ℝ) := (a.r11 u/a.a10+a.r8 u/a.a11)/u+a.r6 u/a.a13+a.r4 u/a.a12

def lift (a : Parameters) (u z y : ℝ) : State :=
  ![a.r11 u*y/(a.a10*u*z),u*z,z,a.r4 u*y,y,a.r6 u*y,a.a1*y,a.r8 u*y,
    a.r6 u*y/(a.a13*z),a.r8 u*y/(a.a11*u*z),a.r11 u*y,a.r4 u*y/(a.a12*z)]

theorem reconstruct (a : Parameters) (ha : a.Valid) {x : State} (hx : IsPos x)
    (h : KineticRelations a x) {u : ℝ} (hux : u * x 2 = x 1) (hu : 0 < u) :
    x = a.lift u (x 2) (x 4) := by
  have z := (hx 2).ne'
  have h6 : x 5 = a.r6 u * x 4 := by
    unfold r6
    have hd : 0 < 1+a.a8*u/a.a13 := add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg ha.h8 hu.le) ha.h13.le)
    field_simp [hd.ne',ha.h13.ne', (add_pos_of_pos_of_nonneg ha.h13 (mul_nonneg ha.h8 hu.le)).ne']
    linear_combination a.a13 * h.kinaseOff.symm + a.a13*a.a9*h.catBalance +
      a.a8*u*h.sidePhosphBind.symm + a.a8*a.a13*x 8*hux
  have h8 : x 7 = a.r8 u * x 4 := by
    unfold r8
    have hd := add_pos (div_pos ha.h6 ha.h11) hu
    rw [div_mul_eq_mul_div, eq_div_iff hd.ne']
    field_simp [ha.h11.ne']
    linear_combination a.a11*u*h.phosphOff.symm + a.a6*h.sideKinaseBind.symm +
      a.a6*a.a11*x 9*hux.symm
  have h4 : x 3 = a.r4 u * x 4 := by
    unfold r4
    field_simp [ha.h3.ne']
    linear_combination h.phosphFlow + a.a2*h8
  have h11 : x 10 = a.r11 u * x 4 := by
    unfold r11
    field_simp [ha.h5.ne']
    linear_combination h.kinaseFlow + a.a4*h6 + h.catBalance
  funext i
  fin_cases i <;> dsimp [lift] <;> first
    | assumption | exact hux.symm | exact h.catBalance
    | (field_simp [z,hu.ne',ha.h10.ne',ha.h11.ne',ha.h12.ne',ha.h13.ne'];
       first
       | linear_combination h.kinaseBind + h11 + a.a10*x 0*hux
       | linear_combination h.sidePhosphBind + h6
       | linear_combination h.sideKinaseBind + h8 + a.a11*x 9*hux
       | linear_combination h.phosphBind + h4)

end Parameters
end
end CatalysisHopfERK.ERK
