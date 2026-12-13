import Lean.Elab.Term

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunReflect
set_option maxRecDepth 200000
set_option maxHeartbeats 0

structure Config where
  n : Nat
  cutoff : Nat
  slopeDen : Nat
  ampDen : Nat
  betaDen : Nat
  pDen : Nat
deriving Inhabited

def unit : Int := 1000000000
def q (x : Int) (d : Nat) : Rat := Rat.divInt x (d : Int)

structure Window where
  amp : Nat
  bands : List (Nat × Nat × Int)
deriving Inhabited

structure Sector where
  lo : Rat
  hi : Rat
  left : List (Nat × Int)
  right : List (Nat × Int)
deriving Inhabited

def allPairs (ws : List Window) : List (Nat × Nat × Nat × Nat × Int) := Id.run do
  let mut out := []
  for w in ws do
    for (l,h,v) in w.bands do
      for (m,n,b) in w.bands do
        out := (l,h,m,n,(w.amp:Int)*v*b)::out
  return out

def coeff (s : Sector) (side : Bool) (key : Nat)
    (p : Nat × Nat × Nat × Nat × Int) : Int := Id.run do
  let (l,h,m,n,v) := p
  let r := (s.hi+s.lo)/2
  if max (l:Rat) (m*r) >= min (h:Rat) (n*r) then return 0
  let plus := if (h:Rat)<n*r then (!side && key==h) else (side && key==n)
  let minus := if (l:Rat)>m*r then (!side && key==l) else (side && key==m)
  return (if plus then v else 0) - (if minus then v else 0)

def sectorOK (ws : List Window) (ss : List Sector) : Bool := Id.run do
  let ps := allPairs ws
  let keys := (ws.flatMap fun w => w.bands.flatMap fun (l,h,_) => [l,h]).eraseDups
  let mut x := (0:Rat)
  for s in ss do
    if s.lo != x || s.hi <= x then return false
    for (l,h,m,n,_) in ps do
      for a in [l,h] do
        for b in [m,n] do
          if s.lo*b<a && (a:Rat)<s.hi*b then return false
    for (side,terms) in [(false,s.left),(true,s.right)] do
      if !(terms.all fun (i,_) => keys.contains i) then return false
      for k in keys do
        let got := (terms.map fun (j,v) => if k==j then v else 0).sum
        if got != (ps.map (coeff s side k)).sum then return false
    x := s.hi
  return x==1

inductive Map (α : Type) where
  | nil
  | node (k : Nat) (v : α) (left right : Map α)
deriving Inhabited

def Map.get {α : Type} [Inhabited α] (m : Map α) (k : Nat) : α :=
  match m with
  | .nil => default
  | .node i v l r => if k<i then l.get k else if i<k then r.get k else v

def Map.left {α : Type} : Map α → Map α | .node _ _ l _ => l | .nil => .nil
def Map.right {α : Type} : Map α → Map α | .node _ _ _ r => r | .nil => .nil

abbrev IV := Int × Int
-- Validated Taylor polynomials on integer unit intervals, stored in ascending order.
-- R = x*P'. The rotation propagator bounds (R-sin,R'-cos) by the sum of
-- initial error, seam jumps and sup |R''+R| on all preceding intervals.
def large : Int := 10^35
def derivative (p : List Int) : List Int :=
  p.tail.zipIdx.map fun (v,i) => v*(i+1 : Nat)

def blocksOK (ps : List (List Int)) : Bool := Id.run do
  if ps.isEmpty then return false
  let mut osc := (0:Int)
  let mut seams := (0:Int)
  let mut v := (0:Int)
  let mut r := (0:Int)
  let mut rp := large
  for (p,t) in ps.zipIdx do
    if p.length<3 then return false
    let d := derivative p
    let y := (t*(d.head!) : Int) ::
      ((d.zipIdx).map fun (z,i) => z+(t:Int)*d[i+1]?.getD 0)
    let yp := derivative y
    let ypp := derivative yp
    if t==0 && y.head! != 0 then return false
    osc := osc + (y.head!-r).natAbs + (yp.head!-rp).natAbs +
      ((y.zipIdx.map fun (z,i) => (z+ypp[i]?.getD 0).natAbs).sum:Nat)
    seams := seams + (v-p.head!).natAbs
    v := p.sum
    r := y.sum
    rp := yp.sum
  return (ps.length*osc+seams)*unit*1000 <= large

-- Fixed-point Horner interval on 0<=num/den<=1, rounding outward.
def localHorner (num den : Int) : List Int → Int
  | [] => 0
  | a::p => a + (localHorner num den p * num)/den

def siOK (c : Config) (ps : List (List Int)) (k : Nat) (v : IV) : Bool :=
  let m := k*c.cutoff
  let d := c.n*c.slopeDen
  let t := m/d
  match ps[t]? with
  | none => false
  | some p =>
    let l := localHorner (m%d) d p
    -- Each floor loses less than one at 0<=u<1.
    v.1*large*1000<=l*unit*1000-large &&
      (l+p.length)*unit*1000+large<=v.2*large*1000

def primOK (c : Config) (ps : List (List Int)) : Map IV → Bool
  | .nil => true
  | .node k v l r => siOK c ps k v && primOK c ps l && primOK c ps r

-- Missing or duplicated keys must never create a spurious interval at x>0.
def Map.findPair (m : Map IV) (k : Nat) : Option IV :=
  match m with
  | .nil => none
  | .node i v l r => if k<i then l.findPair k else if i<k then r.findPair k else some v

structure Band where
  l : Int
  r : Int
  err : Int
deriving Inhabited
structure Row where
  p : Int
  qv : Int
  low : Int
  bands : List (Band × Band)
deriving Inhabited

def sumOK (c : Config) (si : Map IV) (i h : Nat) (ts : List (Nat × Int)) (bd : Band) : Bool := Id.run do
  if bd.err<0 then return true
  let denom := c.ampDen*c.betaDen^2
  let mut l := (0:Int)
  let mut r := (0:Int)
  let mut cv := 0
  let ix := i*c.cutoff
  let ix2 := max 1 (ix*ix)
  for (v,y) in ts do
    let some (vl,vu) := si.findPair (v*i) | return false
    let some (wl,wu) := si.findPair (v*(i+h)) | return false
    l := l+y*(if y>0 then vu else vl)
    r := r+y*(if y>0 then wu else wl)
    let a := v*v*ix2
    let b := 2*c.slopeDen*(v*ix*c.n+c.slopeDen*c.n^2)
    cv := cv + y.natAbs*(if i==0 then a else min a b)
  return l<=bd.l*denom && r<=bd.r*denom &&
    (cv*(h*c.cutoff)^2:Int)*unit <= bd.err*(16*c.slopeDen^2*ix2*c.n^2*denom)

abbrev Knots := List (Nat × Nat)

def Map.ordered (m : Map Nat) : Knots :=
  match m with
  | .nil => []
  | .node i v l r => l.ordered ++ (i,v)::r.ordered

def bracket (m : Map Nat) (x : Nat) (lo hi : Nat × Nat) : (Nat × Nat) × (Nat × Nat) :=
  match m with
  | .nil => (lo,hi)
  | .node i v l r => if x<i then bracket l x lo (i,v) else if i<x then bracket r x (i,v) hi
    else ((i,v),(i,v))

def sampleOK (c : Config) (m : Map Nat) (i : Nat) (v : Int) : Bool :=
  let ((a,p),(b,w)) := bracket m i (0,0) (c.n,0)
  if a==b then v*c.pDen<=(p:Int)*unit else
    v*((b-a)*c.pDen) <= ((b-i)*p+(i-a)*w:Int)*unit

def insideOK (c : Config) (z : Row) (i h : Nat) : Map Nat → Bool
  | .nil => true
  | .node k v l r =>
    if k<=i then insideOK c z i h r
    else if i+h<=k then insideOK c z i h l
    else (v:Int)*unit>=z.low*c.pDen &&
      (v:Int)*unit*h >= ((i+h-k:Int)*z.p+(k-i:Int)*z.qv)*c.pDen &&
      insideOK c z i h l && insideOK c z i h r

def rowOK (c : Config) (ks : Map Nat) (ss : List Sector) (si : Map IV)
    (i h : Nat) (z : Row) : Bool := Id.run do
  if z.low<0 || !(sampleOK c ks i (max z.p z.low)) ||
      !(sampleOK c ks (i+h) (max z.qv z.low)) || !(insideOK c z i h ks) then return false
  if z.bands.length != ss.length then return false
  for (s,(a,b)) in ss.zip z.bands do
    if !(sumOK c si i h s.left a && sumOK c si i h s.right b) then return false
  return true

inductive Axis where
  | tip (v : Row)
  | node (v : Row) (l r : Axis)
deriving Inhabited

def Axis.val : Axis → Row | .tip v | .node v .. => v

def axisOK (c : Config) (ks : Map Nat) (ss : List Sector) (si : Map IV)
    (i h : Nat) : Axis → Bool
  | .tip row => rowOK c ks ss si i h row
  | .node row l r => rowOK c ks ss si i h row && 0<h/2 && h%2==0 &&
      axisOK c ks ss si i (h/2) l && axisOK c ks ss si (i+h/2) (h/2) r

-- Integer comparisons with the common coordinate denominator c.n.
abbrev Ray := Int × Int
def leRay (a b : Ray) : Bool := a.1*b.2<=b.1*a.2
def bestCorner (n t p v : Int) (lo hi : Ray) : Bool := Id.run do
  if t<=0 || t*t<=4*p*v*n*n then return true
  let (h,k) := hi
  let (l,m) := lo
  let u := h^3
  let w := k^3
  if v*u*u<=p*w*w then return t*u*w<=n*(p*w*w+v*u*u)
  let u := l^3
  let w := m^3
  return l>0 && v*u*u>=p*w*w && t*u*w<=n*(p*w*w+v*u*u)

def bound (i j h : Nat) (p v : Row) : Int :=
  let ma := max 0 (max p.p p.qv)
  let mb := max 0 (max v.p v.qv)
  let a : Int := 6*(i+h)*ma*h^2+6*(i+h)^2*(max 0 (p.qv-p.p))*h
  let b : Int := 12*(j+h)^3*mb*h^2
  (0 - ((-a)/(8*j^3:Int)) - ((-b)/(8*i^5:Int)))

def intPair (c : Config) (i j h : Nat) (p v : Row) (s : Sector) (aa bb : Band) : Bool := Id.run do
  let n : Int := c.n
  let sl : Ray := (s.lo.num,s.lo.den)
  let sh : Ray := (s.hi.num,s.hi.den)
  let bl : Ray := (j,i+h)
  let bh : Ray := if i==0 then (1,1) else (j+h,i)
  let lo := if leRay sl bl then bl else sl
  let hi := if leRay sh bh then sh else bh
  if leRay hi lo then return true
  if aa.err<0 || bb.err<0 then return false
  let unitX := (c.cutoff:Int)*unit
  let al := n*aa.l-i*unitX
  let ar := n*aa.r-(i+h)*unitX
  let b0 := n*bb.l-j*unitX
  let br := n*bb.r-(j+h)*unitX
  let e := n*(unit+aa.err+bb.err)
  if bestCorner n (e+max al ar+max b0 br) p.low v.low lo hi then return true
  let (u,w) := if min p.p p.qv<0 then (p.low,p.low) else (p.p,p.qv)
  let (z,y) := if min v.p v.qv<0 then (v.low,v.low) else (v.p,v.qv)
  if bestCorner n (e+al+b0) u z lo hi && bestCorner n (e+al+br) u y lo hi &&
    bestCorner n (e+ar+b0) w z lo hi && bestCorner n (e+ar+br) w y lo hi then return true
  if i==0 || j==0 then return false
  -- Upper bounds for the positive second partials times the square of the
  -- cell width / 8. Coordinate scale cancels; each component rounds upward.
  let err := aa.err+bb.err+bound i j h p v+bound j i h v p
  for (x,px,hx) in [(i,p.p,aa.l),(i+h,p.qv,aa.r)] do
    for (y,py,hy) in [(j,v.p,bb.l),(j+h,v.qv,bb.r)] do
      let xx : Int := x^3
      let yy : Int := y^3
      let rhs := xx*yy*(n*(unit+hx+hy+err)-(x+y)*unitX)
      if n*(xx*xx*px+yy*yy*py)<rhs then return false
  return true

inductive Quad where
  | tip
  | diag (ll rl rr : Quad)
  | full (ll lr rl rr : Quad)
deriving Inhabited

def Quad.leaves : Quad → Nat
  | .tip => 1
  | .diag a b c => a.leaves+b.leaves+c.leaves
  | .full a b c d => a.leaves+b.leaves+c.leaves+d.leaves

def quadOK (c : Config) (ss : List Sector) (tail : Rat) (i j h : Nat) (x y : Axis) : Quad → Bool
  | .tip => Id.run do
    if i>0 && ((c.n:Int)-(i+j)*c.cutoff)*(i*c.cutoff)*tail.den+tail.num*c.n^2<=0 then return true
    let p := x.val
    let v := y.val
    for (s,(aa,bb)) in ss.zip (p.bands.zip v.bands) do
      if !(intPair c i j h p v s aa.1 bb.2) then return false
    return true
  | .diag u v w => match x,y with
    | .node _ l r,.node _ l' r' => let d:=h/2
      i==j && quadOK c ss tail i j d l l' u &&
      quadOK c ss tail (i+d) j d r l' v && quadOK c ss tail (i+d) (j+d) d r r' w
    | _,_ => false
  | .full z u v w => match x,y with
    | .node _ l r,.node _ l' r' => let d:=h/2
      j+h<=i && quadOK c ss tail i j d l l' z && quadOK c ss tail i (j+d) d l r' u &&
      quadOK c ss tail (i+d) j d r l' v && quadOK c ss tail (i+d) (j+d) d r r' w
    | _,_ => false

theorem primJoin {c : Config} {ps : List (List Int)} {k : Nat} {v : IV} {l r : Map IV}
    (a : siOK c ps k v = true) (b : primOK c ps l = true) (d : primOK c ps r = true) :
    primOK c ps (.node k v l r) = true := by simp only [primOK, a, b, d, Bool.and_self]

theorem axisJoin {c : Config} {ks : Map Nat} {ss : List Sector} {si : Map IV} {i h : Nat} {row : Row} {l r : Axis}
    (a : (rowOK c ks ss si i h row && 0<h/2 && h%2==0) = true)
    (b : axisOK c ks ss si i (h/2) l = true)
    (d : axisOK c ks ss si (i+h/2) (h/2) r = true) :
    axisOK c ks ss si i h (.node row l r) = true := by
  simp only [axisOK, a, b, d, Bool.and_self]

def Axis.left : Axis → Axis | .node _ l _ => l | .tip r => .tip r
def Axis.right : Axis → Axis | .node _ _ r => r | .tip v => .tip v

theorem diagJoin {c : Config} {ss : List Sector} {t : Rat} {i j h : Nat} {x y : Row} {l r l' r' : Axis} {u v w : Quad}
    (d : (i==j) = true)
    (a : quadOK c ss t i j (h/2) l l' u = true)
    (b : quadOK c ss t (i+h/2) j (h/2) r l' v = true)
    (e : quadOK c ss t (i+h/2) (j+h/2) (h/2) r r' w = true) :
    quadOK c ss t i j h (.node x l r) (.node y l' r') (.diag u v w) = true := by
  simp only [quadOK, d, a, b, e, Bool.and_self]

theorem fullJoin {c : Config} {ss : List Sector} {t : Rat} {i j h : Nat} {x y : Row} {l r l' r' : Axis} {z u v w : Quad}
    (d : decide (j+h<=i) = true)
    (a : quadOK c ss t i j (h/2) l l' z = true)
    (b : quadOK c ss t i (j+h/2) (h/2) l r' u = true)
    (e : quadOK c ss t (i+h/2) j (h/2) r l' v = true)
    (f : quadOK c ss t (i+h/2) (j+h/2) (h/2) r r' w = true) :
    quadOK c ss t i j h (.node x l r) (.node y l' r') (.full z u v w) = true := by
  simp only [quadOK, d, a, b, e, f, Bool.and_self]

def momentNum : Knots → Nat
  | (i,u)::(j,v)::t => (j-i)*((2*i+j)*u+(i+2*j)*v)+momentNum ((j,v)::t)
  | _ => 0

def metaOK (c : Config) (ks : Knots) (ws : List Window) (tail pol unpol fx : Rat) : Bool := Id.run do
  if c.n*c.pDen*c.slopeDen*c.betaDen*c.ampDen*c.cutoff==0 then return false
  if ks.length<2 || ks.head!.1 != 0 || ks.getLast!.1 != c.n then return false
  for ((i,_),(j,_)) in ks.zip ks.tail do
    if j<=i then return false
  for w in ws do
    for (l,h,_) in w.bands do
      if l==0 || h<=l then return false
  let ps := allPairs ws
  let t := (ps.map fun (l,_,_,_,y) => q (2*y.natAbs*c.slopeDen) (l*c.ampDen*c.betaDen^2)).sum
  let m := q (momentNum ks*c.cutoff^2) (6*c.n^2*c.pDen)
  let piU := q 3141592654 1000000000
  let cube := 27*piU*m
  return t==tail && 1-(c.cutoff:Rat)+t/c.cutoff<=0 && cube<=pol^3 &&
    cube<=2*unpol^3 && cube*piU*32<=81*fx^3

end PerdewSunReflect


open Lean Elab Term

namespace PerdewSunReflect

private def parseValue {α : Type} [FromJson α] (s : TSyntax `str) : TermElabM α := do
  let .ok j := Json.parse s.getString | throwError "invalid JSON"
  let .ok a := fromJson? j | throwError "invalid data"
  return a

elab "knots%" s:str : term => do
  return toExpr (← parseValue (α := List (Nat × Nat)) s)

elab "polys%" s:str : term => do
  return toExpr (← parseValue (α := List (List Int)) s)

private def makeMap (xs : Array (Nat × (Int × Int))) (i : Nat) : Nat → Expr
  | 0 => mkApp (mkConst ``Map.nil) (mkConst ``IV)
  | n+1 => Id.run do
    let half := (n+1)/2
    let (k,v) := xs[i+half]!
    return mkApp5 (mkConst ``Map.node) (mkConst ``IV) (toExpr k) (toExpr v)
      (makeMap xs i half) (makeMap xs (i+half+1) (n-half))
termination_by n => n
decreasing_by all_goals omega

elab "siMap%" s:str : term => do
  let v ← parseValue (α := Array (Nat × (Int × Int))) s
  return makeMap v 0 v.size

private structure AxisEntry where
  row : Array Int
  bands : List (Array Int)
  l : Nat
  r : Nat
deriving FromJson

private def mkBand (u : Array Int) (i : Nat) : Expr :=
  mkApp3 (mkConst ``Band.mk) (toExpr u[i]!) (toExpr u[i+1]!) (toExpr u[i+2]!)

elab "axis%" s:str : term => do
  let entries ← parseValue (α := Array AxisEntry) s
  let mut tree : Array Expr := #[]
  let band := Lean.mkConst ``Band
  let product := mkApp2 (mkConst ``Prod [.zero,.zero]) band band
  for e in entries do
    let pairs := e.bands.map fun u =>
      mkApp4 (mkConst ``Prod.mk [.zero,.zero]) band band (mkBand u 0) (mkBand u 3)
    let vals := mkApp4 (mkConst ``Row.mk) (toExpr e.row[0]!) (toExpr e.row[1]!)
      (toExpr e.row[2]!) (pairs.foldr (fun x xs => mkApp3 (Lean.mkConst ``List.cons [.zero]) product x xs) (mkApp (Lean.mkConst ``List.nil [.zero]) product))
    let node := if e.l==0 then mkApp (mkConst ``Axis.tip) vals else
      mkApp3 (mkConst ``Axis.node) vals tree[e.l-1]! tree[e.r-1]!
    tree := tree.push node
  return tree.back!

elab "quad%" s:str : term => do
  let mut tree : Array Expr := #[]
  for c in s.getString.toList do
    if c=='0' then tree := tree.push (mkConst ``Quad.tip)
    else
      let count := if c=='3' then 3 else 4
      let args := tree.extract (tree.size-count) tree.size
      tree := (tree.extract 0 (tree.size-count)).push
        (mkAppN (mkConst (if count==3 then ``Quad.diag else ``Quad.full)) args)
  return tree.back!

end PerdewSunReflect
