import Conjectures.ZZUnimodality.DarrochAndPinned.Enumeration
import Conjectures.ZZUnimodality.DarrochAndPinned.Geometry
import Conjectures.ZZUnimodality.DarrochAndPinned.Pools

namespace ZZDarrochAndPinned
open ZZBlockGraph ZZUnimodality Finset Polynomial
noncomputable section

private def leftList : List Cell := [(-2,0),(-1,-1),(-1,0)]
private def columnList (n : ℕ) : List Cell := [(n,low n),(n,low n+1)]
private def capList (n : ℕ) : List Cell := ((n:ℤ)+1,low n) :: columnList n

private def census (cs : List Cell) (R : Finset Vertex) :=
  degrees (tileList cs) R

private theorem census_poly (cs : List Cell) (R : Finset Vertex) :
    tilePoly (pool cs.toFinset) R = generating (census cs R) := by
  exact local_enumeration cs R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem left_census : ∀ U ⊆ seam 0,
    census leftList (verts leftCap \ U) = if U = {give 0} then [0,0,0,1,1] else [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem column_census : ∀ r ∈ [0,1], ∀ U ⊆ seam (r+1),
    census (columnList r) ((verts (column r) \ {keep r}) \ U) =
      if U = {give (r+1)} then [0,0,1] else [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cap_census : ∀ r ∈ [0,1],
    census (capList r) (verts (cap r) \ {keep r}) = [0,0,0,1,1] := by
  decide +kernel

theorem left_profile (U : Finset Vertex) (h : U ⊆ seam 0) :
    tilePoly (pool leftCap) (verts leftCap \ U) = if U = {give 0} then 3+2*X else 0 := by
  have c := census_poly leftList (verts leftCap \ U)
  change tilePoly (pool leftCap) _ = _ at c
  rw [c,left_census _ h]
  split <;> simp [generating]
  ring

theorem column_profile_small {r : ℕ} (hr : r ∈ [0,1]) (U : Finset Vertex) (h : U ⊆ seam (r+1)) :
    tilePoly (pool (column r)) ((verts (column r) \ {keep r}) \ U) =
      if U = {give (r+1)} then 2+X else 0 := by
  have c := census_poly (columnList r) ((verts (column r) \ {keep r}) \ U)
  rw [show (columnList r).toFinset = column r by simp [columnList,column]] at c
  rw [c,column_census _ hr _ h]
  split <;> simp [generating]
  ring

theorem cap_profile_small {r : ℕ} (hr : r ∈ [0,1]) :
    tilePoly (pool (cap r)) (verts (cap r) \ {keep r}) = 3+2*X := by
  have c := census_poly (capList r) (verts (cap r) \ {keep r})
  rw [show (capList r).toFinset = cap r by simp [capList,columnList,cap,column]] at c
  rw [c,cap_census _ hr]
  simp [generating]; ring

end
end ZZDarrochAndPinned
