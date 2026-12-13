import Conjectures.PerdewSunFx.Sub120.Sub120Inputs

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace PerdewSunFx.Sub120
noncomputable section

def rootCheck (ts : Terms Nat) (i h : Nat) (x : Axis) : Bool :=
  match x.val with | none => true | some w => w.ok sub120Knots samples ts i h

theorem axisJoin {ts : Terms Nat} {i h : Nat} (x : Axis)
    (o : rootCheck ts i h x = true)
    (l : x.left.ok sub120Knots samples ts i (h/2) = true)
    (r : x.right.ok sub120Knots samples ts (i+h/2) (h/2) = true) :
    x.ok sub120Knots samples ts i h = true := by
  cases x with
  | nil => rfl
  | node w a b =>
    simp only [Axis.ok,Bool.and_eq_true]
    exact ⟨⟨o,l⟩,r⟩

theorem diagJoin {s : Sector} {i j h : Nat} {x y : Axis} {a b c : Tile}
    (e : i=j ∧ h=h/2+h/2)
    (p : a.ok s i j (h/2) x.left y.left = true)
    (q : b.ok s (i+h/2) j (h/2) x.right y.left = true)
    (r : c.ok s (i+h/2) (j+h/2) (h/2) x.right y.right = true) :
    (Tile.diag a b c).ok s i j h x y = true := by
  simp only [Tile.ok,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨e,p⟩,q⟩,r⟩

theorem fullJoin {s : Sector} {i j h : Nat} {x y : Axis} {a b c d : Tile}
    (e : h=h/2+h/2)
    (p : a.ok s i j (h/2) x.left y.left = true)
    (q : b.ok s i (j+h/2) (h/2) x.left y.right = true)
    (r : c.ok s (i+h/2) j (h/2) x.right y.left = true)
    (v : d.ok s (i+h/2) (j+h/2) (h/2) x.right y.right = true) :
    (Tile.full a b c d).ok s i j h x y = true := by
  simp only [Tile.ok,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨e,p⟩,q⟩,r⟩,v⟩

end
end PerdewSunFx.Sub120
