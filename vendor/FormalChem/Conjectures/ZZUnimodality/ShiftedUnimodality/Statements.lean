import Conjectures.ZZUnimodality.ShiftedUnimodality.CatacondensedUnimodality

/-! Frozen signatures for the public results. Each statement spells out its binders
and conclusion so the audit can compare the types independently of proof elaboration. -/

namespace ZZUnimodalityProof
open Polynomial
open ZZUnimodality (Cell IsCatacondensedTree AlternatingSides dualGraph zzPoly
  combSystem combSystem_catacondensed verts edges)

theorem Statements.small_graph_unimodal {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V ≤ 24) :
    WeaklyUnimodal ((ZZUnimodality.indepPoly G).comp (X + 1)) :=
  ZZUnimodalityProof.small_graph_unimodal G hn

theorem Statements.centered_reserve_of_box_certificate (box : BoxCertificateHolds)
    {t A : ℝ} (ha : band t A) (F : RForest) :
    variance t (forestPoly F) ≤ A * mean t (forestPoly F) :=
  ZZUnimodalityProof.centered_reserve_of_box_certificate box ha F

theorem Statements.forest_shift_unimodal {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ac : G.IsAcyclic) (lvz : LVZBridgeHypotheses G ac) (box : BoxCertificateHolds) :
    WeaklyUnimodal ((ZZUnimodality.indepPoly G).comp (X + 1)) :=
  ZZUnimodalityProof.forest_shift_unimodal G ac lvz box

theorem Statements.catacondensed_unimodal {H : Finset Cell}
    (tree : IsCatacondensedTree H) (alt : AlternatingSides H)
    (lvz : LVZBridgeHypotheses (dualGraph H) tree.dual_isTree.isAcyclic)
    (box : BoxCertificateHolds) : WeaklyUnimodal (zzPoly H) :=
  ZZUnimodalityProof.catacondensed_unimodal tree alt lvz box

theorem Statements.sellitto_C52_unimodal
    (lvz : LVZBridgeHypotheses (dualGraph sellittoC52) sellitto_geometry.2.1.dual_isTree.isAcyclic)
    (box : BoxCertificateHolds) : WeaklyUnimodal (zzPoly sellittoC52) :=
  ZZUnimodalityProof.sellitto_C52_unimodal lvz box

theorem Statements.comb_unimodal (k : ℕ)
    (lvz : LVZBridgeHypotheses (dualGraph (combSystem k))
      (combSystem_catacondensed k).dual_isTree.isAcyclic)
    (box : BoxCertificateHolds) : WeaklyUnimodal (zzPoly (combSystem k)) :=
  ZZUnimodalityProof.comb_unimodal k lvz box

theorem Statements.sellitto_C52_counts :
    (verts sellittoC52).card = 210 ∧ (edges sellittoC52).card = 261 :=
  ZZUnimodalityProof.sellitto_C52_counts

end ZZUnimodalityProof
