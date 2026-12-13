import Conjectures.ZZUnimodality.PericondensedPoset.PinnedGeometry

namespace ZZDarrochAndPinned
open Finset ZZUnimodality ZZPericondensedPoset

def leftCap : Finset Cell := {(-2,0),(-1,-1),(-1,0)}
def low (n : ℕ) : ℤ := (-(n:ℤ))/2 - (n:ℤ)%2
def column (n : ℕ) : Finset Cell := {((n:ℤ), low n), ((n:ℤ),low n+1)}
def cap (n : ℕ) := insert ((n:ℤ)+1,low n) (column n)
def prefixCells (n : ℕ) := leftCap ∪ (range n).biUnion column

theorem pinned_cells (n : ℕ) : pinnedSystem n = prefixCells n ∪ cap n := rfl
theorem prefix_zero : prefixCells 0 = leftCap := by simp [prefixCells]
theorem prefix_step (n : ℕ) : prefixCells (n+1) = prefixCells n ∪ column n := by
  ext c; simp [prefixCells,range_add_one]; exact or_congr_right or_comm

def give (n : ℕ) : Vertex := (3*((n:ℤ)/2)+(n:ℤ)%2,(n:ℤ)%2-1)
def keep (n : ℕ) : Vertex := (3*((n:ℤ)/2)+2*((n:ℤ)%2)-1,-((n:ℤ)%2))
def seam (n : ℕ) : Finset Vertex := {give n,keep n}

private theorem corner_bounds (a : Cell) {v : Vertex} (hv : v ∈ faceVerts a) :
    let x := v.1-(a.1-a.2)
    let y := v.2-(a.1+2*a.2)
    (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ x+y ∧ x+y ≤ 1) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  fin_cases i <;> simp [corner,dir]

private theorem mem_prefix {a b : ℤ} {n : ℕ} (h : (a,b) ∈ prefixCells n) :
    (a = -2 ∧ b = 0) ∨ (a = -1 ∧ (b = -1 ∨ b = 0)) ∨
      (0 ≤ a ∧ a < n ∧ (b = (-a)/2-a%2 ∨ b = (-a)/2-a%2+1)) := by
  simp only [prefixCells,leftCap,column,mem_union,mem_insert,mem_singleton,mem_biUnion,
    mem_range,Prod.mk.injEq,low] at h
  rcases h with h | ⟨i,hi,h⟩ <;> omega

theorem prefix_cap_overlap (n : ℕ) : verts (prefixCells n) ∩ verts (cap n) ⊆ seam n := by
  rintro ⟨u,v⟩ h
  obtain ⟨⟨a,b⟩,hp,hv⟩ := mem_biUnion.mp (mem_inter.mp h).1
  obtain ⟨⟨c,d⟩,hc,hw⟩ := mem_biUnion.mp (mem_inter.mp h).2
  have ha := mem_prefix hp
  have hl := corner_bounds _ hv
  have hr := corner_bounds _ hw
  dsimp only at hl hr
  simp only [cap,column,mem_insert,mem_singleton,Prod.mk.injEq,low] at hc
  simp only [seam,keep,give,mem_insert,mem_singleton,Prod.mk.injEq]
  have hsep : c ≤ a+1 := by omega
  have hprev : a = (n:ℤ)-1 ∧ c = (n:ℤ) := by omega
  obtain ⟨ea,ec⟩ := hprev
  subst a; subst c
  rcases ha with h|h|h <;> omega

theorem next_seam_disjoint (n : ℕ) : Disjoint (verts (prefixCells n)) (seam (n+1)) := by
  apply disjoint_left.mpr
  rintro ⟨u,v⟩ hp hs
  obtain ⟨⟨a,b⟩,ha,hv⟩ := mem_biUnion.mp hp
  have h := mem_prefix ha
  have hl := corner_bounds _ hv
  dsimp only at hl
  simp only [seam,keep,give,mem_insert,mem_singleton,Prod.mk.injEq,Nat.cast_succ] at hs
  omega

def cellShift (k : ℕ) : Cell ↪ Cell := (Equiv.addLeft (2*(k:ℤ),-(k:ℤ))).toEmbedding
def vertexShift (k : ℕ) : Vertex ↪ Vertex := (Equiv.addLeft (3*(k:ℤ),0)).toEmbedding

theorem column_shift (k r : ℕ) : column (2*k+r) = (column r).map (cellShift k) := by
  simp only [column,map_insert,map_singleton,cellShift,Equiv.coe_toEmbedding,Equiv.coe_addLeft,
    Prod.mk_add_mk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,low]
  congr 2 <;> first | omega | (congr 1; omega)

theorem cap_shift (k r : ℕ) : cap (2*k+r) = (cap r).map (cellShift k) := by
  simp only [cap,map_insert,column_shift,cellShift,Equiv.coe_toEmbedding,Equiv.coe_addLeft,
    Prod.mk_add_mk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,low]
  congr 2; omega

theorem give_shift (k r : ℕ) : give (2*k+r) = vertexShift k (give r) := by
  simp [give,vertexShift,Prod.mk_add_mk]; omega

theorem keep_shift (k r : ℕ) : keep (2*k+r) = vertexShift k (keep r) := by
  simp [keep,vertexShift,Prod.mk_add_mk]; omega

theorem seam_shift (k r : ℕ) : seam (2*k+r) = (seam r).map (vertexShift k) := by
  simp [seam,give_shift,keep_shift]

theorem shift_corner (k : ℕ) (c : Cell) (i : Fin 6) :
    corner (cellShift k c) i = vertexShift k (corner c i) := by
  ext <;> simp [corner,cellShift,vertexShift] <;> ring

theorem shift_face (k : ℕ) (c : Cell) :
    faceVerts (cellShift k c) = (faceVerts c).map (vertexShift k) := by
  ext; simp [faceVerts,shift_corner]

theorem shift_verts (k : ℕ) (H : Finset Cell) :
    verts (H.map (cellShift k)) = (verts H).map (vertexShift k) := by
  induction H using Finset.induction_on with
  | empty => simp [verts]
  | insert c H _ ih =>
    simp only [map_insert,verts,biUnion_insert,map_union,shift_face] at *
    rw [ih]

theorem seam_in_column (n : ℕ) : seam n ⊆ verts (column n) := by
  have e : ∀ r ∈ [0,1], seam r ⊆ verts (column r) := by decide +kernel
  let k := n/2
  let r := n%2
  have ne : n = 2*k+r := by dsimp [k,r]; omega
  have hr : r ∈ [0,1] := by simp [r]; omega
  calc
    seam n = (seam r).map (vertexShift k) := by conv_lhs => rw [ne,seam_shift]
    _ ⊆ (verts (column r)).map (vertexShift k) := map_subset_map.mpr (e r hr)
    _ = verts (column n) := by conv_rhs => rw [ne,column_shift,shift_verts]

theorem seam_distinct (n : ℕ) : give n ≠ keep n := by
  simp [give,keep,Prod.ext_iff]; omega

theorem next_seam_in_column (n : ℕ) : seam (n+1) ⊆ verts (column n) := by
  have e : ∀ r ∈ [0,1], seam (r+1) ⊆ verts (column r) := by decide +kernel
  let k := n/2
  let r := n%2
  have ne : n = 2*k+r := by dsimp [k,r]; omega
  have hr : r ∈ [0,1] := by simp [r]; omega
  calc
    seam (n+1) = (seam (r+1)).map (vertexShift k) := by conv_lhs => rw [ne,Nat.add_assoc,seam_shift]
    _ ⊆ (verts (column r)).map (vertexShift k) := map_subset_map.mpr (e r hr)
    _ = verts (column n) := by conv_rhs => rw [ne,column_shift,shift_verts]

theorem seam_in_prefix (n : ℕ) : seam n ⊆ verts (prefixCells n) := by
  cases n with
  | zero => rw [prefix_zero]; decide +kernel
  | succ n =>
    rw [prefix_step]
    exact (next_seam_in_column n).trans (biUnion_subset_biUnion_of_subset_left _ subset_union_right)

end ZZDarrochAndPinned
