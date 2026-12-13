import Conjectures.PerdewSunFx.Sub120.Sub120Axis
import Conjectures.PerdewSunFx.Sub120.Sub120Tail
import Conjectures.PerdewSunFx.Core.RaySoundness

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120
open Set PerdewSunReflect
noncomputable section

def four (s : Sector) (i j h : Nat) (x y : Row) : Bool :=
  let corner := fun (a b : Int) (p q : Nat) => Certificate.rayOK ((U:ℤ)+a+b) p q i j h s.l s.m s.u s.v
  corner x.l y.l x.p y.p && corner x.l y.r x.p y.q &&
    corner x.r y.l x.q y.p && corner x.r y.r x.q y.q

def simple (s : Sector) (i j h : Nat) (x y : Row) : Bool :=
  Certificate.rayOK ((U:ℤ)+max x.l x.r+max y.l y.r) (min x.p x.q) (min y.p y.q)
    i j h s.l s.m s.u s.v

private theorem mix_le {t a b c d : ℝ} (ht : t ∈ Icc 0 1) (ac : a ≤ c) (bd : b ≤ d) :
    mix t a b ≤ mix t c d := add_le_add
      (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left bd ht.1)

/-- A ray witness chooses one sufficient integer inequality for the cell. -/
inductive RayMethod where
  | nonpos | am | sectorHi | cellHi | sectorLo | cellLo
deriving Inhabited

def RayMethod.check (s : Sector) (T : Int) (p q i j h : Nat) : RayMethod → Bool
  | .nonpos => T ≤ 0
  | .am => T*T ≤ (4*p*q : Nat)
  | .sectorHi => Certificate.upperRay T p q s.u s.v
  | .cellHi => Certificate.upperRay T p q (j+h) i
  | .sectorLo => Certificate.lowerRay T p q s.l s.m
  | .cellLo => Certificate.lowerRay T p q j (i+h)

theorem RayMethod.sound (r : RayMethod) {s : Sector} {T : Int} {p q i j h : Nat}
    (ok : r.check s T p q i j h = true) : Certificate.rayOK T p q i j h s.l s.m s.u s.v = true := by
  cases r <;> simp only [RayMethod.check] at ok <;>
    simp only [Certificate.rayOK,ok,Bool.or_true,Bool.true_or]

def cornerChecks (s : Sector) (i j h : Nat) (x y : Row) (a b c d : RayMethod) : Bool :=
  a.check s ((U:ℤ)+x.l+y.l) x.p y.p i j h && b.check s ((U:ℤ)+x.l+y.r) x.p y.q i j h &&
  c.check s ((U:ℤ)+x.r+y.l) x.q y.p i j h && d.check s ((U:ℤ)+x.r+y.r) x.q y.q i j h

theorem corners_sound {s : Sector} {i j h : Nat} {x y : Row} {a b c d : RayMethod}
    (ok : cornerChecks s i j h x y a b c d = true) : four s i j h x y = true := by
  simp only [cornerChecks,Bool.and_eq_true] at ok
  simp only [four,Bool.and_eq_true]
  exact ⟨⟨⟨a.sound ok.1.1.1,b.sound ok.1.1.2⟩,c.sound ok.1.2⟩,d.sound ok.2⟩

inductive Tile where
  | skip | tail
  | ray (a b c d : RayMethod)
  | single (a : RayMethod)
  | diag (ll rl rr : Tile)
  | full (ll lr rl rr : Tile)
deriving Inhabited

def Tile.ok (s : Sector) (i j h : Nat) (x y : Axis) : Tile → Bool
  | .skip => (i+h)*s.u ≤ j*s.v || (j+h)*s.m ≤ i*s.l
  | .tail => tailCell i j
  | .ray a b c d => match x.val,y.val with | some p,some q => cornerChecks s i j h p q a b c d | _,_ => false
  | .single a => match x.val,y.val with
    | some p,some q => a.check s ((U:ℤ)+max p.l p.r+max q.l q.r) (min p.p p.q) (min q.p q.q) i j h
    | _,_ => false
  | .diag ll rl rr => decide (i=j ∧ h=h/2+h/2) &&
      ll.ok s i j (h/2) x.left y.left && rl.ok s (i+h/2) j (h/2) x.right y.left &&
      rr.ok s (i+h/2) (j+h/2) (h/2) x.right y.right
  | .full ll lr rl rr => decide (h=h/2+h/2) &&
      ll.ok s i j (h/2) x.left y.left && lr.ok s i (j+h/2) (h/2) x.left y.right &&
      rl.ok s (i+h/2) j (h/2) x.right y.left && rr.ok s (i+h/2) (j+h/2) (h/2) x.right y.right

private theorem geometry {i j h : Nat} {a b : ℝ} (bp : 0 < b) (ba : b ≤ a)
    (ha : a ∈ Ico (coord i) (coord (i+h))) (hb : b ∈ Ico (coord j) (coord (j+h))) :
    j < (b/a)*(i+h) ∧ (b/a)*i < j+h := by
  have ap := bp.trans_le ba
  have rp := div_pos bp ap
  have eq : b/a*a=b := div_mul_cancel₀ _ ap.ne'
  have H := mul_lt_mul_of_pos_left ha.2 rp
  have K := mul_le_mul_of_nonneg_left ha.1 rp.le
  simp only [coord,Nat.cast_add,Nat.cast_ofNat] at H K hb
  constructor <;> linarith only [H,K,hb.1,hb.2,eq]

theorem sector_ray {ks : Knots} {s : Sector} {i j h : Nat} {x y : Row}
    (hx : x.Sound ks s.left i h) (hy : y.Sound ks s.right j h) (ok : four s i j h x y = true ∨ simple s i j h x y = true)
    {a b : ℝ} (bp : 0 < b) (ba : b ≤ a) (au : a < 2)
    (L : s.l ≤ b/a*s.m) (H : b/a*s.v ≤ s.u)
    (ha : a ∈ Ico (coord i) (coord (i+h))) (hb : b ∈ Ico (coord j) (coord (j+h))) :
    a^3*b^3*(1-a-b+(wave s.left a+wave s.right b)/D) ≤ radial ks a+radial ks b := by
  let r := b/a
  let t := frac i h a
  let u := frac j h b
  have ap := bp.trans_le ba
  have rp : 0 < r := div_pos bp ap
  obtain ⟨lo,hi⟩ := geometry bp ba ha hb
  have corner (A B : Int) (p q : Nat) (ok' : Certificate.rayOK ((U:ℤ)+A+B) p q i j h s.l s.m s.u s.v = true) :
      (U:ℝ)+A+B ≤ p/r^3+q*r^3 := by
    simpa only [Int.cast_add,Int.cast_natCast] using
      (Certificate.ray_bound ok' rp lo.le hi.le L H)
  let bound := fun (A B : Int) (p q : Nat) => (U:ℝ)+A+B ≤ p/r^3+q*r^3
  have corners : (bound x.l y.l x.p y.p ∧ bound x.l y.r x.p y.q) ∧
      (bound x.r y.l x.q y.p ∧ bound x.r y.r x.q y.q) := by
    rcases ok with fourOK | singleOK
    · simp only [four,Bool.and_eq_true] at fourOK
      exact ⟨⟨corner _ _ _ _ fourOK.1.1.1,corner _ _ _ _ fourOK.1.1.2⟩,
        corner _ _ _ _ fourOK.1.2,corner _ _ _ _ fourOK.2⟩
    · have R := corner (max x.l x.r) (max y.l y.r) (min x.p x.q) (min y.p y.q) singleOK
      have mono {A B : Int} {p q : Nat} (hA : A ≤ max x.l x.r) (hB : B ≤ max y.l y.r)
          (hp : min x.p x.q ≤ p) (hq : min y.p y.q ≤ q) : bound A B p q := by
        dsimp only [bound]
        apply le_trans (add_le_add (add_le_add (le_refl (U:ℝ)) ((Int.cast_le (R := ℝ)).2 hA)) ((Int.cast_le (R := ℝ)).2 hB))
        apply R.trans
        exact add_le_add (div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity))
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity))
      exact ⟨⟨mono (le_max_left ..) (le_max_left ..) (min_le_left ..) (min_le_left ..),
        mono (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)⟩,
        mono (le_max_right ..) (le_max_left ..) (min_le_right ..) (min_le_left ..),
        mono (le_max_right ..) (le_max_right ..) (min_le_right ..) (min_le_right ..)⟩
  have c1 := mix_le (frac_mem hb) corners.1.1 corners.1.2
  have c2 := mix_le (frac_mem hb) corners.2.1 corners.2.2
  have c := mix_le (frac_mem ha) c1 c2
  have ew : U*(1-a-b+(wave s.left a+wave s.right b)/D) ≤
      mix t x.p x.q/r^3+mix u y.p y.q*r^3 := by
    dsimp only [bound,t,u,mix] at c ⊢
    have v := hx.upper ha
    have w := hy.upper hb
    dsimp only [mix] at v w
    norm_num only [Nat.cast_ofNat] at c v w ⊢
    simp only [div_eq_mul_inv] at c v w ⊢
    linarith only [v,w,c]
  have P := hx.minor ha ⟨ap.le,au⟩
  have Q := hy.minor hb ⟨bp.le,ba.trans_lt au⟩
  refine le_trans ?_ (add_le_add P Q)
  calc
    _ ≤ a^3*b^3*((mix t x.p x.q/r^3+mix u y.p y.q*r^3)/U) := by
      gcongr
      exact (le_div_iff₀ (by norm_num : (0:ℝ)<U)).2 (by linarith only [ew])
    _ = _ := by dsimp only [r,t,u]; field_simp

private theorem half_right {i h : ℕ} (eq : h=h/2+h/2) {x : ℝ}
    (hx : x ∈ Ico (coord i) (coord (i+h))) (hr : coord (i+h/2) ≤ x) :
    x ∈ Ico (coord (i+h/2)) (coord (i+h/2+h/2)) :=
  ⟨hr,(show i+h/2+h/2=i+h by omega) ▸ hx.2⟩

theorem Tile.sound {ks : Knots} {m : Map IV} (sm : SampleBounds m) (s : Sector)
    (hm : 0 < s.m) (hv : 0 < s.v) (t : Tile) {i j h : Nat} {x y : Axis}
    (ax : x.ok ks m s.left i h = true) (ay : y.ok ks m s.right j h = true)
    (ok : t.ok s i j h x y = true) {a b C : ℝ} (bp : 0 < b) (ba : b ≤ a) (au : a < 2)
    (L : s.l ≤ b/a*s.m) (H : b/a*s.v ≤ s.u) (cs : C = (wave s.left a+wave s.right b)/D)
    (ht : a*C ≤ PerdewSunFx.Sub120.tail)
    (ha : a ∈ Ico (coord i) (coord (i+h))) (hb : b ∈ Ico (coord j) (coord (j+h))) :
    a^3*b^3*(1-a-b+C) ≤ radial ks a+radial ks b := by
  induction t generalizing i j h x y with
  | skip =>
    obtain ⟨lo,hi⟩ := geometry bp ba ha hb
    simp only [Tile.ok,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with e | e
    · have z : ((i:ℝ)+h)*s.u ≤ j*s.v := by exact_mod_cast e
      linarith only [mul_lt_mul_of_pos_right lo (Nat.cast_pos.mpr hv : 0<(s.v:ℝ)),
        mul_le_mul_of_nonneg_right H (show 0≤(i:ℝ)+h by positivity),z]
    · have z : ((j:ℝ)+h)*s.m ≤ i*s.l := by exact_mod_cast e
      linarith only [mul_lt_mul_of_pos_right hi (Nat.cast_pos.mpr hm : 0<(s.m:ℝ)),
        mul_le_mul_of_nonneg_right L (Nat.cast_nonneg i),z]
  | tail =>
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg (bp.le.trans ba) _) (pow_nonneg bp.le _)) (tail_cell ok ha.1 hb.1 ht)).trans
      (add_nonneg (ks.rad_nonneg ..) (ks.rad_nonneg ..))
  | ray f₁ f₂ f₃ f₄ =>
    simp only [Tile.ok] at ok
    split at ok <;> try contradiction
    rename_i _ _ ex ey
    rw [cs]
    exact sector_ray (Row.sound sm (x.get ax ex)) (Row.sound sm (y.get ay ey)) (Or.inl (corners_sound ok)) bp ba au L H ha hb
  | single rule =>
    simp only [Tile.ok] at ok
    split at ok <;> try contradiction
    rename_i _ _ ex ey
    rw [cs]
    exact sector_ray (Row.sound sm (x.get ax ex)) (Row.sound sm (y.get ay ey)) (Or.inr (rule.sound ok)) bp ba au L H ha hb
  | diag ll rl rr ill irl irr =>
    simp only [Tile.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with ⟨⟨⟨⟨rfl,eq⟩,o1⟩,o2⟩,o3⟩
    obtain ⟨xl,xr⟩ := x.parts ax
    obtain ⟨yl,yr⟩ := y.parts ay
    by_cases A : a < coord (i+h/2)
    · exact ill xl yl o1 ⟨ha.1,A⟩ ⟨hb.1,ba.trans_lt A⟩
    · by_cases B : b < coord (i+h/2)
      · exact irl xr yl o2 (half_right eq ha (le_of_not_gt A)) ⟨hb.1,B⟩
      · exact irr xr yr o3 (half_right eq ha (le_of_not_gt A)) (half_right eq hb (le_of_not_gt B))
  | full ll lr rl rr ill ilr irl irr =>
    simp only [Tile.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with ⟨⟨⟨⟨eq,o1⟩,o2⟩,o3⟩,o4⟩
    obtain ⟨xl,xr⟩ := x.parts ax
    obtain ⟨yl,yr⟩ := y.parts ay
    by_cases A : a < coord (i+h/2) <;> by_cases B : b < coord (j+h/2)
    · exact ill xl yl o1 ⟨ha.1,A⟩ ⟨hb.1,B⟩
    · exact ilr xl yr o2 ⟨ha.1,A⟩ (half_right eq hb (le_of_not_gt B))
    · exact irl xr yl o3 (half_right eq ha (le_of_not_gt A)) ⟨hb.1,B⟩
    · exact irr xr yr o4 (half_right eq ha (le_of_not_gt A)) (half_right eq hb (le_of_not_gt B))

end
end PerdewSunFx.Sub120
