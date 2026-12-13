import Conjectures.PerdewSunFx.Core.SinePolynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunFx.Certificate
open PerdewSunReflect

def grid : Nat := 4096
def precision : Nat := 1000000000

structure Bounds where
  p : Nat
  l3 : Int
  r3 : Int
  lAll : Int
  rAll : Int
deriving Inhabited, Lean.FromJson

inductive CoverAxis where
  | leaf (v : Bounds)
  | node (v : Bounds) (l r : CoverAxis)
deriving Inhabited

def CoverAxis.val : CoverAxis → Bounds
  | .leaf v | .node v .. => v

def CoverAxis.left : CoverAxis → CoverAxis
  | .leaf v => .leaf v
  | .node _ l _ => l

def CoverAxis.right : CoverAxis → CoverAxis
  | .leaf v => .leaf v
  | .node _ _ r => r

def nested (a b : Bounds) : Bool :=
  a.p ≤ b.p && b.l3 ≤ a.l3 && b.r3 ≤ a.r3 && b.lAll ≤ a.lAll && b.rAll ≤ a.rAll

/-- Weighted endpoint upper bounds in units of 1/(100 * precision).
    The input coordinate is an integer multiple of 1/grid. -/
def endpointRows (m : Map IV) (i : Nat) : Option (Int × Int × Int × Int) := do
  let (a,_) ← m.findPair (8*33*i)
  let (_,b) ← m.findPair (8*99*i)
  let (c,_) ← m.findPair (8*39*i)
  let (d,_) ← m.findPair (8*64*i)
  let (_,e) ← m.findPair (8*78*i)
  let (_,f) ← m.findPair (8*128*i)
  pure (-39*a,39*b,-39*a-44*c-34*d,39*b+44*e+34*f)

def chordOK (i h : Nat) (A B V : Int) (K : Nat) : Bool :=
  let g : Int := grid
  let den := 256*g^2
  let e : Int := K*h^2*precision
  (A*g - 100*i*precision)*256*g + e ≤ 100*V*den &&
    (B*g - 100*(i+h)*precision)*256*g + e ≤ 100*V*den

def leafBands (m : Map IV) (i h : Nat) (v : Bounds) : Bool :=
  if grid ≤ i then
    1000*(precision : Int) ≤ v.l3 && 1000*(precision : Int) ≤ v.r3 &&
    1000*(precision : Int) ≤ v.lAll && 1000*(precision : Int) ≤ v.rAll
  else
    match endpointRows m i, endpointRows m (i+h) with
    | some (a,b,c,d), some (e,f,g,j) =>
      chordOK i h a e v.l3 (39*33^2) && chordOK i h b f v.r3 (39*99^2) &&
      chordOK i h c g v.lAll (39*33^2+44*39^2+34*64^2) &&
      chordOK i h d j v.rAll (39*99^2+44*78^2+34*128^2)
    | _,_ => false

def coverAxisOK (m : Map IV) (i h : Nat) : CoverAxis → Bool
  | .leaf v => leafBands m i h v
  | .node v l r =>
    decide (0 < h/2 ∧ h = h/2 + h/2) &&
      nested v l.val && nested v r.val &&
      coverAxisOK m i (h/2) l && coverAxisOK m (i+h/2) (h/2) r

def coverMoment (i h : Nat) : CoverAxis → Nat
  | .leaf v => v.p * ((i+h)^2 - i^2)
  | .node _ l r => coverMoment i (h/2) l + coverMoment (i+h/2) (h/2) r

def upperRay (T : Int) (p q u v : Nat) : Bool :=
  0 < u && 0 < v && q*u^6 ≤ p*v^6 && T*u^3*v^3 ≤ (p*v^6+q*u^6 : Nat)

def lowerRay (T : Int) (p q u v : Nat) : Bool :=
  0 < u && 0 < v && p*v^6 ≤ q*u^6 && T*u^3*v^3 ≤ (p*v^6+q*u^6 : Nat)

def rayOK (T : Int) (p q i j h l m u v : Nat) : Bool :=
  -- Strict exclusion retains a shared edge that is itself a sector boundary.
  (i+h)*u < j*v || (j+h)*m < i*l ||
  T ≤ 0 || T*T ≤ (4*p*q : Nat) ||
  upperRay T p q u v || upperRay T p q (j+h) i ||
  lowerRay T p q l m || lowerRay T p q j (i+h)

def tailCell (i j : Nat) : Bool :=
  0 < i && (grid - (i+j : Int))*i*34320 + 7801*grid^2 ≤ 0

def tileOK (i j h : Nat) (x y : Bounds) : Bool :=
  tailCell i j ||
    (rayOK ((grid : Int)*precision - ((i+j)*precision : Nat))
      (grid*x.p) (grid*y.p) i j h 0 1 1 3 &&
     rayOK ((precision : Int)+x.l3+y.r3) x.p y.p i j h 1 3 1 2 &&
     rayOK ((precision : Int)+x.lAll+y.rAll) x.p y.p i j h 1 2 1 1)

def coverOK (i j h : Nat) (x y : CoverAxis) : Quad → Bool
  | .tip => tileOK i j h x.val y.val
  | .diag a b c =>
    match x,y with
    | .node _ l r,.node _ s t => i == j &&
      coverOK i j (h/2) l s a && coverOK (i+h/2) j (h/2) r s b &&
      coverOK (i+h/2) (j+h/2) (h/2) r t c
    | _,_ => false
  | .full a b c d =>
    match x,y with
    | .node _ l r,.node _ s t =>
      coverOK i j (h/2) l s a && coverOK i (j+h/2) (h/2) l t b &&
      coverOK (i+h/2) j (h/2) r s c && coverOK (i+h/2) (j+h/2) (h/2) r t d
    | _,_ => false

end PerdewSunFx.Certificate

namespace PerdewSunFx.Certificate
open PerdewSunReflect

theorem sampleJoin {k : Nat} {v : IV} {l r : Map IV}
    (a : fastOK k v = true) (b : allFast l = true) (c : allFast r = true) :
    allFast (.node k v l r) = true := by simp only [allFast,a,b,c,Bool.and_self]

theorem coverAxisJoin {m : Map IV} {v : Bounds} {l r : CoverAxis} {i h : Nat}
    (a : (decide (0 < h/2 ∧ h=h/2+h/2) && nested v l.val && nested v r.val) = true)
    (b : coverAxisOK m i (h/2) l = true) (c : coverAxisOK m (i+h/2) (h/2) r = true) :
    coverAxisOK m i h (.node v l r) = true := by simp only [coverAxisOK,a,b,c,Bool.and_self]

theorem coverDiagJoin {i j h : Nat} {x y : Bounds} {l r s t : CoverAxis} {a b c : Quad}
    (e : (i==j) = true) (p : coverOK i j (h/2) l s a = true)
    (q : coverOK (i+h/2) j (h/2) r s b = true)
    (v : coverOK (i+h/2) (j+h/2) (h/2) r t c = true) :
    coverOK i j h (.node x l r) (.node y s t) (.diag a b c) = true := by
  simp only [coverOK,e,p,q,v,Bool.and_self]

theorem coverFullJoin {i j h : Nat} {x y : Bounds} {l r s t : CoverAxis} {a b c d : Quad}
    (p : coverOK i j (h/2) l s a = true) (q : coverOK i (j+h/2) (h/2) l t b = true)
    (v : coverOK (i+h/2) j (h/2) r s c = true)
    (w : coverOK (i+h/2) (j+h/2) (h/2) r t d = true) :
    coverOK i j h (.node x l r) (.node y s t) (.full a b c d) = true := by
  simp only [coverOK,p,q,v,w,Bool.and_self]

end PerdewSunFx.Certificate
