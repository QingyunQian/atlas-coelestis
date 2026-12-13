import Conjectures.ZZUnimodality.Catacondensed.EnclosureData
import Conjectures.ZZUnimodality.Catacondensed.Activity
import Conjectures.ZZUnimodality.Catacondensed.Price

namespace ZZCatacondensedUnimod
noncomputable section
open ZZUnimodalityProof

structure EnclosureRow where
  nodes : ℤ
  pBin : ℤ
  chiBin : ℤ
  large : ℤ
  pLo : ℤ
  pHi : ℤ
  chiLo : ℤ
  chiHi : ℤ
  fLo : ℤ
  hLo : ℤ
  deriving Inhabited

structure Slab where
  tail : Bool
  lo : ℤ
  hi : ℤ
  a : ℤ
  nodeCap : ℤ
  pBins : ℤ
  chiBins : ℤ
  cells : List EnclosureRow

-- The certificate uses a fixed JSON schema with signed decimal integers.
-- Every decoder here is total, including the string and list traversals.
private def numbers (s : String) : Option (List ℤ) := (s.splitOn ",").mapM String.toInt?

private def decodeRow (s : String) : Option EnclosureRow := do
  let [m,i,k,b,pl,pu,cl,cu,f,h] ← numbers s | none
  return ⟨m,i,k,b,pl,pu,cl,cu,f,h⟩

private def decodeSlab (s : String) : Option Slab := do
  let [name,body] := s.splitOn ",\"params\":[" | none
  let tail ← match name with
    | "\"kind\":\"variance\"" => some false
    | "\"kind\":\"tail\"" => some true
    | _ => none
  let [params,raw] := body.splitOn "],\"cells\":[[" | none
  let [lo,hi,a,n,p,c] ← numbers params | none
  let [rows,""] := raw.splitOn "]]" | none
  let cells ← (rows.splitOn "],[").mapM decodeRow
  return ⟨tail,lo,hi,a,n,p,c,cells⟩

def publishedSlabs : Option (List Slab) := do
  let raw : String := enclosureData
  let json := String.ofList (raw.toList.filter (!·.isWhitespace))
  let ["",rest] := json.splitOn "[{" | none
  let [body,""] := rest.splitOn "}]" | none
  (body.splitOn "},{").mapM decodeSlab

-- Check that the embedded table is readable by the same decoder used in the proposition.
#guard (publishedSlabs.map fun slabs => (slabs.length, (slabs.map (·.cells.length)).sum)) == some (18,9727)

def ticks (n : ℤ) : ℝ := n/100000

structure CellPoint where
  row : EnclosureRow
  p : ℝ
  chi : ℝ

def inCell (sl : Slab) (v : CellPoint) : Prop :=
  v.row ∈ sl.cells ∧ ticks v.row.pLo ≤ v.p ∧ v.p ≤ ticks v.row.pHi ∧
    ticks v.row.chiLo ≤ v.chi ∧ v.chi ≤ ticks v.row.chiHi

def odds (cs : List CellPoint) (t : ℝ) := t*(cs.map (fun c => 1-c.p)).prod
def angularP (cs : List CellPoint) (t : ℝ) := odds cs t/(1+odds cs t)
def delta (cs : List CellPoint) := 1-(cs.map CellPoint.chi).sum
def straightU (L : ℕ) (t p : ℝ) := L*t*(1-p)/(1+L*t*(1-p))
def lowerF (cs : List CellPoint) := (cs.map (fun c => ticks c.row.fLo)).sum
def lowerH (cs : List CellPoint) := (cs.map (fun c => ticks c.row.hLo)).sum

/-- Per-row arithmetic closure. The only real input parameters are the slab activity,
two child occupancy/excess pairs at most, and the straight-extension mixing weight.
The last length bucket covers the entire interval up to one. -/
def SlabClosed (sl : Slab) : Prop :=
  ∀ (t : ℝ), ticks sl.lo ≤ t → t ≤ ticks sl.hi →
  ∀ cs : List CellPoint, cs.length ≤ 2 → (∀ c ∈ cs, inCell sl c) →
  ∀ (L : Fin 17) (u : ℝ),
  let p := angularP cs t
  let δ := delta cs
  let c := p*δ
  let χ := c+(1-c)*u
  let A := ticks sl.a
  let F := lowerF cs
  let H := lowerH cs
  let R := (1-p)*F+p*(A+H)-p*(1-p)*δ^2
  straightU L t p ≤ u → u ≤ (if L.val=16 then 1 else straightU L t p) →
  ∃ r, inCell sl ⟨r,p+(1-p)*u,χ⟩ ∧
    r.nodes = min sl.nodeCap (1+(cs.map (fun x => x.row.nodes)).sum) ∧
    r.large = (if sl.tail && decide (0 < L.val) then 1 else 0) ∧ ticks r.hLo ≤ F ∧
    (if sl.tail then
       ticks r.fLo ≤ F+χ-(10/7)*(if L.val=16 then 1/2 else weight (L.val+1)) ∨
       ∃ left a right, cs = left++a::right ∧
         ticks r.fLo ≤ lowerF (left++right)+ticks a.row.hLo+a.chi+χ-
           (10/7)*((if a.row.large=1 then 1/2 else weight 2)+
             (if L.val=16 then 1/2 else weight L.val))
     else ticks r.fLo ≤ (1-u)*R+u*(A+F)-u*(1-u)*(1-c)^2)

def BlockEnclosureCertificateHolds : Prop := ∃ slabs, publishedSlabs = some slabs ∧
  (slabs.map (fun sl => sl.cells.length)).sum = 9727 ∧
  (∀ sl ∈ slabs, SlabClosed sl ∧ ∀ r ∈ sl.cells, 0 < r.fLo) ∧
  (∀ {t A : ℝ}, band t A → ∃ sl ∈ slabs, sl.tail = false ∧
    ticks sl.lo ≤ t ∧ t ≤ ticks sl.hi ∧ ticks sl.a ≤ A) ∧
  ∃ sl ∈ slabs, sl.tail = true ∧ ticks sl.lo ≤ 10/3 ∧ 10/3 ≤ ticks sl.hi

end
end ZZCatacondensedUnimod
