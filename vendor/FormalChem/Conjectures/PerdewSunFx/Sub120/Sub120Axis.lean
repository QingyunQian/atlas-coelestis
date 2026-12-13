import Conjectures.PerdewSunFx.Sub120.Sub120Curvature
import Conjectures.PerdewSunFx.Sub120.Sub120Sectors
import Conjectures.PerdewSunFx.Core.CertReflect

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120
open Set PerdewSunReflect
noncomputable section

def SampleBounds (m : Map IV) : Prop := ∀ {k : Nat} {v : IV}, m.findPair k = some v →
  (v.1:ℝ)/U ≤ si ((k:ℝ)/G) ∧ si ((k:ℝ)/G) ≤ (v.2:ℝ)/U

def edgeSum (m : Map IV) (i : Nat) : Terms Nat → Option Int
  | [] => some 0
  | (k,c)::ts => do
    let v ← m.findPair (k*i)
    let rest ← edgeSum m i ts
    return c*(if 0 < c then v.2 else v.1)+rest

theorem edge_sound {m : Map IV} (sm : SampleBounds m) (i : Nat) (ts : Terms Nat)
    {z : Int} (e : edgeSum m i ts = some z) : U*wave ts (coord i) ≤ (z:ℝ) := by
  induction ts generalizing z with
  | nil => simp [edgeSum] at e; simp [← e,wave,value]
  | cons w ts ih =>
    rcases w with ⟨k,c⟩
    cases hv : m.findPair (k*i) with
    | none => simp [edgeSum,hv] at e
    | some v =>
      cases he : edgeSum m i ts with
      | none => simp [edgeSum,hv,he] at e
      | some q =>
        simp [edgeSum,hv,he] at e
        subst z
        have h := sm hv
        have ek : (↑(k*i):ℝ)/G = k*coord i := by simp [coord];ring
        rw [ek] at h
        have hrest := ih he
        change (U:ℝ)*(c*si (k*coord i)+wave ts (coord i)) ≤ _
        by_cases hc : 0 < c
        · have hc' : (0:ℝ) ≤ c := by exact_mod_cast hc.le
          simp only [ite_eq_left hc,Int.cast_add,Int.cast_mul]
          linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num : (0:ℝ)<U)).mp h.2) hc',hrest]
        · have hc' : (c:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hc
          simp only [ite_eq_right hc,Int.cast_add,Int.cast_mul]
          linarith only [mul_le_mul_of_nonpos_left ((div_le_iff₀ (by norm_num : (0:ℝ)<U)).mp h.1) hc',hrest]

def curvature (i : Nat) : Terms Nat → Nat
  | [] => 0
  | (k,c)::ts => c.natAbs*curvatureNum i k+curvature i ts

theorem wave_chord (ts : Terms Nat) (i h : Nat) (t : ℝ) (ht : t ∈ Icc 0 1) :
    let a := coord i
    let b := coord (i+h)
    wave ts (mix t a b) ≤ mix t (wave ts a) (wave ts b) +
      ((curvature i ts:ℝ)/curvatureDen i)*(b-a)^2/16 := by
  intro a b
  induction ts with
  | nil => simp [wave,value,mix,curvature]
  | cons z ts ih =>
    rcases z with ⟨k,c⟩
    have E := si_grid_chord i h k ht
    change |si (k*mix t a b) - mix t (si (k*a)) (si (k*b))| ≤ _ at E
    have hc := mul_le_mul_of_nonneg_left E (abs_nonneg (c:ℝ))
    rw [← abs_mul] at hc
    have hs := (le_abs_self _).trans hc
    change (c:ℝ)*si (k*mix t a b)+wave ts (mix t a b) ≤
      mix t ((c:ℝ)*si (k*a)+wave ts a) ((c:ℝ)*si (k*b)+wave ts b)+_
    simp only [curvature,Nat.cast_add,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
    dsimp only [a,b,mix] at hs ih ⊢
    simp only [div_eq_mul_inv] at hs ih ⊢
    linarith only [ih,hs]

structure Row where
  p : Nat
  q : Nat
  l : Int
  r : Int
deriving Inhabited

def chordEnd (z : Int) (k h start i : Nat) (A : Int) : Bool :=
  (z*G-(D:ℤ)*U*i)*(16*G)*curvatureDen start+(k:ℤ)*h^2*U ≤ A*(16*G^2*D*curvatureDen start:Nat)

def Row.ok (ks : Knots) (m : Map IV) (ts : Terms Nat) (i h : Nat) (w : Row) : Bool :=
  ks.minor 0 657925 262144 0 i h w.p w.q &&
    match edgeSum m i ts,edgeSum m (i+h) ts with
    | some a,some b => chordEnd a (curvature i ts) h i i w.l && chordEnd b (curvature i ts) h i (i+h) w.r
    | _,_ => false

def radial (ks : Knots) := ks.rad 0 657925 262144 0

structure Row.Sound (ks : Knots) (ts : Terms Nat) (i h : Nat) (w : Row) : Prop where
  minor : ∀ {x : ℝ}, x ∈ Ico (coord i) (coord (i+h)) → x ∈ Ico 0 2 →
    x^6 * (mix (frac i h x) w.p w.q / U) ≤ radial ks x
  upper : ∀ {x : ℝ}, x ∈ Ico (coord i) (coord (i+h)) →
    U*(wave ts x / D - x) ≤ mix (frac i h x) w.l w.r

theorem Row.sound {ks : Knots} {m : Map IV} (sm : SampleBounds m) {ts : Terms Nat} {i h : Nat}
    {w : Row} (ok : w.ok ks m ts i h = true) : w.Sound ks ts i h := by
  simp only [Row.ok,Bool.and_eq_true] at ok
  constructor
  · intro x hx hz
    exact ks.minor_sound hx (by norm_num [coord]; exact hz) ok.1
  · intro x hx
    obtain ⟨_,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i a b ha hb
    simp only [Bool.and_eq_true] at ok
    let t := frac i h x
    have T := frac_mem hx
    have X := mix_coord hx
    have C := wave_chord ts i h t T
    dsimp only at C
    rw [show mix t (coord i) (coord (i+h)) = x from X] at C
    have endB (v : Nat) (n A : Int) (en : edgeSum m v ts = some n)
        (ok' : chordEnd n (curvature i ts) h i v A = true) :
        U*(wave ts (coord v)/D - coord v + ((curvature i ts:ℝ)/curvatureDen i)*(coord (i+h)-coord i)^2/(16*D)) ≤ (A:ℝ) := by
      have Z := edge_sound sm v ts en
      have H := (Int.cast_le (R := ℝ)).2 (of_decide_eq_true ok' : _ ≤ (_:ℤ))
      simp only [coord,Nat.cast_add,Nat.cast_ofNat,Int.cast_add,Int.cast_sub,Int.cast_natCast,
        Int.cast_mul,Int.cast_pow,Nat.cast_mul,Nat.cast_pow] at H Z ⊢
      norm_num at H
      have dp : (0:ℝ) < curvatureDen i := Nat.cast_pos.mpr (curvatureDen_pos i)
      apply le_of_mul_le_mul_right _ dp
      field_simp
      linarith only [mul_le_mul_of_nonneg_right Z dp.le,H]
    have L := endB i a w.l ha ok.1
    have R := endB (i+h) b w.r hb ok.2
    have TL : 0 ≤ 1-t := sub_nonneg.mpr T.2
    have TR : 0 ≤ t := T.1
    change _ ≤ mix t _ _
    dsimp only [mix] at C X ⊢
    norm_num only [Nat.cast_ofNat] at L R ⊢
    linarith only [mul_le_mul_of_nonneg_left L TL,mul_le_mul_of_nonneg_left R TR,C,
      show (1-t)*coord i + t*coord (i+h) = x from X]

inductive Axis where
  | nil
  | node (w : Option Row) (l r : Axis)
deriving Inhabited

def Axis.val : Axis → Option Row | .nil => none | .node w .. => w
def Axis.left : Axis → Axis | .nil => .nil | .node _ l _ => l
def Axis.right : Axis → Axis | .nil => .nil | .node _ _ r => r
def Axis.ok (ks : Knots) (m : Map IV) (ts : Terms Nat) (i h : Nat) : Axis → Bool
  | .nil => true
  | .node w l r => (match w with | none => true | some a => a.ok ks m ts i h) &&
    l.ok ks m ts i (h/2) && r.ok ks m ts (i+h/2) (h/2)

theorem Axis.parts {ks : Knots} {m : Map IV} {ts : Terms Nat} {i h : Nat} (ax : Axis)
    (ok : ax.ok ks m ts i h = true) :
    ax.left.ok ks m ts i (h/2) = true ∧ ax.right.ok ks m ts (i+h/2) (h/2) = true := by
  cases ax with
  | nil => exact ⟨rfl,rfl⟩
  | node w l r =>
    simp only [Axis.ok,Bool.and_eq_true] at ok
    exact ⟨ok.1.2,ok.2⟩

theorem Axis.get {ks : Knots} {m : Map IV} {ts : Terms Nat} {i h : Nat} (ax : Axis)
    (ok : ax.ok ks m ts i h = true) {w : Row} (v : ax.val = some w) : w.ok ks m ts i h = true := by
  cases ax with
  | nil => cases v
  | node o l r =>
    change o = some w at v
    subst o
    simp only [Axis.ok,Bool.and_eq_true] at ok
    exact ok.1.1

end
end PerdewSunFx.Sub120
