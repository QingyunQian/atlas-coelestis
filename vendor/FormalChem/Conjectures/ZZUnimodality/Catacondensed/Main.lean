import Conjectures.ZZUnimodality.Catacondensed.Applications
import Conjectures.ZZUnimodality.Catacondensed.Transfer
import Conjectures.ZZUnimodality.Catacondensed.Window

namespace ZZCatacondensedUnimod
open Polynomial ZZUnimodality ZZBlockGraph ZZUnimodalityProof

theorem general_catacondensed_zzPoly_unimodal
    (certificate : BlockEnclosureCertificateHolds) (darroch : DarrochModeBound)
    (lvz : LVZGeneralTheorem56) {H : Finset Cell} (tree : IsCatacondensedTree H) :
    IsWeaklyUnimodal (zzPoly H) := by
  classical
  obtain ⟨s,_,identity⟩ := catacondensed_shape_identity tree
  rw [identity]
  apply shift_unimodal_of_variance_and_price s.graph darroch lvz
  · rw [← total_graph]; exact certified_variance certificate s
  · rw [← total_graph]; exact certified_tail_price certificate s

end ZZCatacondensedUnimod
