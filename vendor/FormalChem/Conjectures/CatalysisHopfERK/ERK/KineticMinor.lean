import Conjectures.CatalysisHopfERK.ERK.Frames
import Conjectures.CatalysisHopfERK.ERK.Reduction

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics Matrix
noncomputable section

private def minor146_146 (k : Rates (Fin 18)) (x : State) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![k 8,0,k 10*x 2;
    0,-k 12 - k 14,k 13*x 1;
    0,k 12,-k 10*x 2 - k 13*x 1]

private theorem minor146_146_det (k : Rates (Fin 18)) (x : State) :
    (minor146_146 k x).det = k 8*(k 10*k 12*x 2 + k 10*k 14*x 2 + k 13*k 14*x 1) := by

  rw [det_fin_three]
  change (k 8)*(-k 12 - k 14)*(-k 10*x 2 - k 13*x 1) - (k 8)*(k 13*x 1)*(k 12) - (0)*(0)*(-k 10*x 2 - k 13*x 1) + (0)*(k 13*x 1)*(0) + (k 10*x 2)*(0)*(k 12) - (k 10*x 2)*(-k 12 - k 14)*(0) = _
  ring

private def minor0146_1468 (k : Rates (Fin 18)) (x : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-k 7 - k 8,0,0,k 6*x 2;
    k 8,0,k 10*x 2,0;
    0,-k 12 - k 14,k 13*x 1,0;
    0,k 12,-k 10*x 2 - k 13*x 1,0]

private theorem minor0146_1468_det (k : Rates (Fin 18)) (x : State) :
    (minor0146_1468 k x).det = -k 6*k 8*x 2*(k 10*k 12*x 2 + k 10*k 14*x 2 + k 13*k 14*x 1) := by

  have h0 : (minor0146_1468 k x).submatrix (((0:Fin 4).succAbove)) ((3:Fin 4).succAbove) = minor146_146 k x := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

  rw [det_succ_column _ 3]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change (-1:ℝ)^(0+3)*(k 6*x 2)*((minor0146_1468 k x).submatrix (((0:Fin 4).succAbove)) ((3:Fin 4).succAbove)).det + ((-1:ℝ)^(1+3)*0*_ + ((-1:ℝ)^(2+3)*0*_ + ((-1:ℝ)^(3+3)*0*_ + 0))) = _
  rw [h0,minor146_146_det]
  ring

private def minor01468_13468 (k : Rates (Fin 18)) (x : State) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-k 7 - k 8,0,0,0,k 6*x 2;
    k 8,0,0,k 10*x 2,0;
    0,0,-k 12 - k 14,k 13*x 1,0;
    0,0,k 12,-k 10*x 2 - k 13*x 1,0;
    k 7,k 3,k 14,0,-k 6*x 2]

private theorem minor01468_13468_det (k : Rates (Fin 18)) (x : State) :
    (minor01468_13468 k x).det = k 3*k 6*k 8*x 2*(k 10*k 12*x 2 + k 10*k 14*x 2 + k 13*k 14*x 1) := by

  have h4 : (minor01468_13468 k x).submatrix (((4:Fin 5).succAbove)) ((1:Fin 5).succAbove) = minor0146_1468 k x := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

  rw [det_succ_column _ 1]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change (-1:ℝ)^(0+1)*0*_ + ((-1:ℝ)^(1+1)*0*_ + ((-1:ℝ)^(2+1)*0*_ + ((-1:ℝ)^(3+1)*0*_ + ((-1:ℝ)^(4+1)*(k 3)*((minor01468_13468 k x).submatrix (((4:Fin 5).succAbove)) ((1:Fin 5).succAbove)).det + 0)))) = _
  rw [h4,minor0146_1468_det]
  ring

private def minor014568_134568 (k : Rates (Fin 18)) (x : State) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-k 7 - k 8,0,0,0,0,k 6*x 2;
    k 8,0,0,0,k 10*x 2,0;
    0,0,-k 12 - k 14,0,k 13*x 1,0;
    0,k 5,0,-k 15*x 2 - k 4*x 1,0,0;
    0,0,k 12,0,-k 10*x 2 - k 13*x 1,0;
    k 7,k 3,k 14,0,0,-k 6*x 2]

private theorem minor014568_134568_det (k : Rates (Fin 18)) (x : State) :
    (minor014568_134568 k x).det = -k 3*k 6*k 8*x 2*(k 15*x 2 + k 4*x 1)*(k 10*k 12*x 2 + k 10*k 14*x 2 + k 13*k 14*x 1) := by

  have h3 : (minor014568_134568 k x).submatrix (((3:Fin 6).succAbove)) ((3:Fin 6).succAbove) = minor01468_13468 k x := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

  rw [det_succ_column _ 3]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change (-1:ℝ)^(0+3)*0*_ + ((-1:ℝ)^(1+3)*0*_ + ((-1:ℝ)^(2+3)*0*_ + ((-1:ℝ)^(3+3)*(-k 15*x 2 - k 4*x 1)*((minor014568_134568 k x).submatrix (((3:Fin 6).succAbove)) ((3:Fin 6).succAbove)).det + ((-1:ℝ)^(4+3)*0*_ + ((-1:ℝ)^(5+3)*0*_ + 0))))) = _
  rw [h3,minor01468_13468_det]
  ring

private def minor01246_14568 (k : Rates (Fin 18)) (x : State) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-k 7 - k 8,0,0,0,k 6*x 2;
    k 8,0,0,k 10*x 2,0;
    0,0,k 15*x 2,0,0;
    0,-k 12 - k 14,0,k 13*x 1,0;
    0,k 12,0,-k 10*x 2 - k 13*x 1,0]

private theorem minor01246_14568_det (k : Rates (Fin 18)) (x : State) :
    (minor01246_14568 k x).det = -k 15*k 6*k 8*x 2^2*(k 10*k 12*x 2 + k 10*k 14*x 2 + k 13*k 14*x 1) := by

  have h2 : (minor01246_14568 k x).submatrix (((2:Fin 5).succAbove)) ((2:Fin 5).succAbove) = minor0146_1468 k x := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

  rw [det_succ_column _ 2]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change (-1:ℝ)^(0+2)*0*_ + ((-1:ℝ)^(1+2)*0*_ + ((-1:ℝ)^(2+2)*(k 15*x 2)*((minor01246_14568 k x).submatrix (((2:Fin 5).succAbove)) ((2:Fin 5).succAbove)).det + ((-1:ℝ)^(3+2)*0*_ + ((-1:ℝ)^(4+2)*0*_ + 0)))) = _
  rw [h2,minor0146_1468_det]
  ring

private def minor012468_134568 (k : Rates (Fin 18)) (x : State) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-k 7 - k 8,0,0,0,0,k 6*x 2;
    k 8,0,0,0,k 10*x 2,0;
    0,0,0,k 15*x 2,0,0;
    0,0,-k 12 - k 14,0,k 13*x 1,0;
    0,0,k 12,0,-k 10*x 2 - k 13*x 1,0;
    k 7,k 3,k 14,0,0,-k 6*x 2]

private theorem minor012468_134568_det (k : Rates (Fin 18)) (x : State) :
    (minor012468_134568 k x).det = -k 15*k 3*k 6*k 8*x 2^2*(k 10*k 12*x 2 + k 10*k 14*x 2 + k 13*k 14*x 1) := by

  have h5 : (minor012468_134568 k x).submatrix (((5:Fin 6).succAbove)) ((1:Fin 6).succAbove) = minor01246_14568 k x := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

  rw [det_succ_column _ 1]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change (-1:ℝ)^(0+1)*0*_ + ((-1:ℝ)^(1+1)*0*_ + ((-1:ℝ)^(2+1)*0*_ + ((-1:ℝ)^(3+1)*0*_ + ((-1:ℝ)^(4+1)*0*_ + ((-1:ℝ)^(5+1)*(k 3)*((minor012468_134568 k x).submatrix (((5:Fin 6).succAbove)) ((1:Fin 6).succAbove)).det + 0))))) = _
  rw [h5,minor01246_14568_det]
  ring

private def minor0124568_1234568 (k : Rates (Fin 18)) (x : State) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![-k 7 - k 8,0,0,0,0,0,k 6*x 2;
    k 8,0,0,0,0,k 10*x 2,0;
    0,-k 16 - k 17,0,0,k 15*x 2,0,0;
    0,0,0,-k 12 - k 14,0,k 13*x 1,0;
    0,k 16,k 5,0,-k 15*x 2 - k 4*x 1,0,0;
    0,0,0,k 12,0,-k 10*x 2 - k 13*x 1,0;
    k 7,0,k 3,k 14,0,0,-k 6*x 2]

private theorem minor0124568_1234568_det (k : Rates (Fin 18)) (x : State) :
    (minor0124568_1234568 k x).det = -k 3*k 6*k 8*x 2*(k 10*k 12*x 2 + k 10*k 14*x 2 + k 13*k 14*x 1)*(k 15*k 17*x 2 + k 16*k 4*x 1 + k 17*k 4*x 1) := by

  have h2 : (minor0124568_1234568 k x).submatrix (((2:Fin 7).succAbove)) ((1:Fin 7).succAbove) = minor014568_134568 k x := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

  have h4 : (minor0124568_1234568 k x).submatrix (((4:Fin 7).succAbove)) ((1:Fin 7).succAbove) = minor012468_134568 k x := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

  rw [det_succ_column _ 1]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change (-1:ℝ)^(0+1)*0*_ + ((-1:ℝ)^(1+1)*0*_ + ((-1:ℝ)^(2+1)*(-k 16 - k 17)*((minor0124568_1234568 k x).submatrix (((2:Fin 7).succAbove)) ((1:Fin 7).succAbove)).det + ((-1:ℝ)^(3+1)*0*_ + ((-1:ℝ)^(4+1)*(k 16)*((minor0124568_1234568 k x).submatrix (((4:Fin 7).succAbove)) ((1:Fin 7).succAbove)).det + ((-1:ℝ)^(5+1)*0*_ + ((-1:ℝ)^(6+1)*0*_ + 0)))))) = _
  rw [h2,minor014568_134568_det,h4,minor012468_134568_det]
  ring

private def minor01234568_12345678 (k : Rates (Fin 18)) (x : State) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![-k 7 - k 8,0,0,0,0,0,0,k 6*x 2;
    k 8,0,0,0,0,k 10*x 2,0,0;
    0,-k 16 - k 17,0,0,k 15*x 2,0,0,0;
    0,0,-k 3 - k 5,0,k 4*x 1,0,k 2,0;
    0,0,0,-k 12 - k 14,0,k 13*x 1,0,0;
    0,k 16,k 5,0,-k 15*x 2 - k 4*x 1,0,0,0;
    0,0,0,k 12,0,-k 10*x 2 - k 13*x 1,0,0;
    k 7,0,k 3,k 14,0,0,0,-k 6*x 2]

private theorem minor01234568_12345678_det (k : Rates (Fin 18)) (x : State) :
    (minor01234568_12345678 k x).det = k 2*k 3*k 6*k 8*x 2*(k 10*k 12*x 2 + k 10*k 14*x 2 + k 13*k 14*x 1)*(k 15*k 17*x 2 + k 16*k 4*x 1 + k 17*k 4*x 1) := by

  have h3 : (minor01234568_12345678 k x).submatrix (((3:Fin 8).succAbove)) ((6:Fin 8).succAbove) = minor0124568_1234568 k x := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

  rw [det_succ_column _ 6]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change (-1:ℝ)^(0+6)*0*_ + ((-1:ℝ)^(1+6)*0*_ + ((-1:ℝ)^(2+6)*0*_ + ((-1:ℝ)^(3+6)*(k 2)*((minor01234568_12345678 k x).submatrix (((3:Fin 8).succAbove)) ((6:Fin 8).succAbove)).det + ((-1:ℝ)^(4+6)*0*_ + ((-1:ℝ)^(5+6)*0*_ + ((-1:ℝ)^(6+6)*0*_ + ((-1:ℝ)^(7+6)*0*_ + 0))))))) = _
  rw [h3,minor0124568_1234568_det]
  ring

def kineticMinor (k : Rates (Fin 18)) (x : State) : Matrix (Fin 9) (Fin 9) ℝ :=
  !![0,-k 7 - k 8,0,0,0,0,0,0,k 6*x 2;
    0,k 8,0,0,0,0,k 10*x 2,0,0;
    0,0,-k 16 - k 17,0,0,k 15*x 2,0,0,0;
    0,0,0,-k 3 - k 5,0,k 4*x 1,0,k 2,0;
    0,0,0,0,-k 12 - k 14,0,k 13*x 1,0,0;
    0,0,k 16,k 5,0,-k 15*x 2 - k 4*x 1,0,0,0;
    0,0,0,0,k 12,0,-k 10*x 2 - k 13*x 1,0,0;
    k 0*x 1,0,0,0,0,0,0,-k 1 - k 2,0;
    0,k 7,0,k 3,k 14,0,0,0,-k 6*x 2]

theorem kineticMinor_det (k : Rates (Fin 18)) (x : State) :
    (kineticMinor k x).det = -k 0*k 2*k 3*k 6*k 8*x 1*x 2*(k 10*k 12*x 2 + k 10*k 14*x 2 + k 13*k 14*x 1)*(k 15*k 17*x 2 + k 16*k 4*x 1 + k 17*k 4*x 1) := by

  have h7 : (kineticMinor k x).submatrix (((7:Fin 9).succAbove)) ((0:Fin 9).succAbove) = minor01234568_12345678 k x := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

  rw [det_succ_column _ 0]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change (-1:ℝ)^(0+0)*0*_ + ((-1:ℝ)^(1+0)*0*_ + ((-1:ℝ)^(2+0)*0*_ + ((-1:ℝ)^(3+0)*0*_ + ((-1:ℝ)^(4+0)*0*_ + ((-1:ℝ)^(5+0)*0*_ + ((-1:ℝ)^(6+0)*0*_ + ((-1:ℝ)^(7+0)*(k 0*x 1)*((kineticMinor k x).submatrix (((7:Fin 9).succAbove)) ((0:Fin 9).succAbove)).det + ((-1:ℝ)^(8+0)*0*_ + 0)))))))) = _
  rw [h7,minor01234568_12345678_det]
  ring

theorem kineticMinor_neg {k : Rates (Fin 18)} (hk : Admissible k) {x : State} (hx : IsPos x) :
    (kineticMinor k x).det < 0 := by
  rw [kineticMinor_det]
  have p (j : Fin 18) (h : j ≠ 4 := by decide) := hk.other_pos j h
  have h4 := hk.on_nonneg
  have x1 := hx 1
  have x2 := hx 2

  have h0 := p 0

  have h2 := p 2

  have h3 := p 3

  have h6 := p 6

  have h8 := p 8

  have h10 := p 10

  have h12 := p 12

  have h13 := p 13

  have h14 := p 14

  have h15 := p 15

  have h16 := p 16

  have h17 := p 17

  rw [neg_mul,neg_mul,neg_mul,neg_mul,neg_mul,neg_mul,neg_mul,neg_mul,neg_lt_zero]
  positivity

set_option maxHeartbeats 2500000 in
theorem kineticMinor_entry {R : Type} [Fintype R] [DecidableEq R] (N : Network R)
    (k : Rates R) (k' : Rates (Fin 18)) (hode : ∀ x, N.massActionVF k x = paperODE k' x)
    (x : State) (i j : Fin 9) :
    tailCoords (erkFDeriv N k x (fixedColumn (.inr j))) i = kineticMinor k' x i j := by
  change erkFDeriv N k x _ _ = _
  rw [ambient_entry _ _ _ hode]
  fin_cases i <;> fin_cases j <;>
    norm_num [fixedColumn,fixedIndex,reorder,naturalIndex,finSumFinEquiv,Equiv.swap_apply_def,Pi.single_apply,paperODE,kineticMinor] <;> ring

end
end CatalysisHopfERK.ERK
