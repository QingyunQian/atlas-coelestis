import Conjectures.CatalysisHopfERK.ERK.FullStability
import Conjectures.CatalysisHopfERK.ERK.KonZeroStability

namespace CatalysisHopfERK.ERK
open ChemPaperLib.Kinetics Matrix
noncomputable section

namespace FullWitness

theorem stable_witness : ∃ x : Fin 5 → State, Function.Injective x ∧
    ∀ i, erkFullNet.IsPosEquilibrium rates (x i) ∧ totals (x i) = (107/25,37/10,1) ∧
      (i.val % 2 = 0 → IsHurwitzStable erkFullNet rates (x i)) := by
  obtain ⟨u,hm,hroot⟩ := roots
  have dom (i) : 0 < u i ∧ (u i ≤ 27/10 ∨ 4 ≤ u i) := by
    obtain ⟨⟨ha,hb⟩,_⟩ := hroot i
    fin_cases i <;> norm_num [lo,hi] at ha hb ⊢ <;> constructor <;> first | linarith | left; linarith | right; linarith
  have spec (i) := physical (dom i).1 (dom i).2
  have eq (i) : erkFullNet.IsPosEquilibrium rates (state (u i)) :=
    ⟨(spec i).1,kinetic (dom i).1.ne' (spec i).2.1 (spec i).2.2⟩
  have hscale (i) : 0 < scale (u i) := by
    have hu := (dom i).1
    have hz := (spec i).1 2
    change 0 < num (u i)/den (u i)/10 at hz
    have hnd : 0 < num (u i)*den (u i) := by
      rcases div_pos_iff.mp (show 0 < num (u i)/den (u i) by linarith) with h | h
      · exact mul_pos h.1 h.2
      · exact mul_pos_of_neg_of_neg h.1 h.2
    dsimp only [scale]
    rw [mul_assoc]
    exact mul_pos (by positivity) hnd
  refine ⟨fun i => state (u i),?_,fun i => ⟨eq i,
    conserved (dom i).1.ne' (spec i).2.1 (spec i).2.2 (hroot i).2,?_⟩⟩
  · have ratio (i) : state (u i) 1 / state (u i) 2 = u i := by
      apply (div_eq_iff ((spec i).1 2).ne').2
      dsimp [state]
      ring
    intro i j h
    exact hm.injective ((ratio i).symm.trans ((congrArg (fun x : State => x 1/x 2) h).trans (ratio j)))
  · intro heven
    refine ⟨eq i,?_⟩
    have hI := (hroot i).1
    fin_cases i <;> norm_num at heven
    · exact stable0 hI (hscale _) (spec _).2.1 (spec _).2.2
    · exact stable2 hI (hscale _) (spec _).2.1 (spec _).2.2
    · exact stable4 hI (hscale _) (spec _).2.1 (spec _).2.2

end FullWitness

namespace KonZeroWitness

theorem stable_witness : ∃ x : Fin 3 → State, Function.Injective x ∧
    ∀ i, erkKonZeroNet.IsPosEquilibrium rates (x i) ∧ totals (x i) = (5,7/5,1) ∧
      (i.val % 2 = 0 → IsHurwitzStable erkKonZeroNet rates (x i)) := by
  obtain ⟨u,hm,hroot⟩ := roots
  have dom (i) : 0 < u i ∧ (u i < 7/5) := by
    obtain ⟨⟨ha,hb⟩,_⟩ := hroot i
    fin_cases i <;> norm_num [lo,hi] at ha hb ⊢ <;> constructor <;> linarith
  have spec (i) := physical (dom i).1 (dom i).2
  have eq (i) : erkKonZeroNet.IsPosEquilibrium rates (state (u i)) :=
    ⟨(spec i).1,kinetic (dom i).1.ne' (spec i).2.1 (spec i).2.2⟩
  have hscale (i) : 0 < scale (u i) := by
    have hu := (dom i).1
    have hr := (dom i).2
    have hd : 0 < 2-u i := by linarith
    unfold scale num den
    positivity
  refine ⟨fun i => state (u i),?_,fun i => ⟨eq i,
    conserved (dom i).1.ne' (spec i).2.1 (spec i).2.2 (hroot i).2,?_⟩⟩
  · have ratio (i) : state (u i) 1 / state (u i) 2 = u i := by
      apply (div_eq_iff ((spec i).1 2).ne').2
      dsimp [state]
      ring
    intro i j h
    exact hm.injective ((ratio i).symm.trans ((congrArg (fun x : State => x 1/x 2) h).trans (ratio j)))
  · intro heven
    refine ⟨eq i,?_⟩
    have hI := (hroot i).1
    fin_cases i <;> norm_num at heven
    · exact stable0 hI (hscale _) (spec _).2.1 (spec _).2.2
    · exact stable2 hI (hscale _) (spec _).2.1 (spec _).2.2

end KonZeroWitness

end
end CatalysisHopfERK.ERK
