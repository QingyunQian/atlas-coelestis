import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Counterexamples
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Hurwitz
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Net4Lyapunov
import Conjectures.CatalysisHopfERK.FeliuKaihnsa.Net5Lyapunov

namespace CatalysisHopfERK.FeliuKaihnsa.Statement

/-! ## General calculus and minimality -/

alias massActionJac_apply := CatalysisHopfERK.FeliuKaihnsa.massActionJac_apply
alias jac_flux := CatalysisHopfERK.FeliuKaihnsa.jac_flux
alias root_isStoich := CatalysisHopfERK.FeliuKaihnsa.root_isStoich
alias eigen_charpoly := CatalysisHopfERK.FeliuKaihnsa.eigen_charpoly

/-! ## Three species and five reactions -/

alias net5_motif := CatalysisHopfERK.FeliuKaihnsa.net5_motif
alias net5_channels := CatalysisHopfERK.FeliuKaihnsa.net5_channels
alias net5_molecularity := CatalysisHopfERK.FeliuKaihnsa.net5_molecularity
alias net5_stoich := CatalysisHopfERK.FeliuKaihnsa.net5_stoich
alias net5_positive := CatalysisHopfERK.FeliuKaihnsa.net5_positive
alias net5_equilibrium := CatalysisHopfERK.FeliuKaihnsa.net5_equilibrium
alias net5_jacobian := CatalysisHopfERK.FeliuKaihnsa.net5_jacobian
alias net5_witness_on_branch := CatalysisHopfERK.FeliuKaihnsa.net5_witness_on_branch
alias net5_charpoly := CatalysisHopfERK.FeliuKaihnsa.net5_charpoly
alias net5_pair := CatalysisHopfERK.FeliuKaihnsa.net5_pair
alias net5_third_eigenvalue := CatalysisHopfERK.FeliuKaihnsa.net5_third_eigenvalue
alias net5_branch_eq := CatalysisHopfERK.FeliuKaihnsa.net5_branch_eq
alias net5_branch_charpoly := CatalysisHopfERK.FeliuKaihnsa.net5_branch_charpoly
alias net5_eigenvalue_data := CatalysisHopfERK.FeliuKaihnsa.net5_eigenvalue_data
alias net5_crossing := CatalysisHopfERK.FeliuKaihnsa.net5_crossing
alias translated5_real := CatalysisHopfERK.FeliuKaihnsa.translated5_real
alias net5Deleted_flux := CatalysisHopfERK.FeliuKaihnsa.net5Deleted_flux
alias net5Deleted_charpoly := CatalysisHopfERK.FeliuKaihnsa.net5Deleted_charpoly
alias net5Deleted_jac := CatalysisHopfERK.FeliuKaihnsa.net5Deleted_jac
alias net5Deleted_no_crossing := CatalysisHopfERK.FeliuKaihnsa.net5Deleted_no_crossing
alias net5Deleted_no_pair := CatalysisHopfERK.FeliuKaihnsa.net5Deleted_no_pair
alias net5Deleted_distinct := CatalysisHopfERK.FeliuKaihnsa.net5Deleted_distinct

/-! ## Minimal rank-two example -/

alias net4_motif := CatalysisHopfERK.FeliuKaihnsa.net4_motif
alias net4_channels := CatalysisHopfERK.FeliuKaihnsa.net4_channels
alias net4_conservation := CatalysisHopfERK.FeliuKaihnsa.net4_conservation
alias net4_positive := CatalysisHopfERK.FeliuKaihnsa.net4_positive
alias net4_equilibrium := CatalysisHopfERK.FeliuKaihnsa.net4_equilibrium
alias net4_reduced_jacobian := CatalysisHopfERK.FeliuKaihnsa.net4_reduced_jacobian
alias net4_witness_rate := CatalysisHopfERK.FeliuKaihnsa.net4_witness_rate
alias net4_jacobian := CatalysisHopfERK.FeliuKaihnsa.net4_jacobian
alias net4_charpoly := CatalysisHopfERK.FeliuKaihnsa.net4_charpoly
alias onLeaf_apply := CatalysisHopfERK.FeliuKaihnsa.onLeaf_apply
alias net4_pair := CatalysisHopfERK.FeliuKaihnsa.net4_pair
alias net4_zero_not_stoich := CatalysisHopfERK.FeliuKaihnsa.net4_zero_not_stoich
alias net4_branch := CatalysisHopfERK.FeliuKaihnsa.net4_branch
alias net4_eigenvalue_data := CatalysisHopfERK.FeliuKaihnsa.net4_eigenvalue_data
alias net4_crossing := CatalysisHopfERK.FeliuKaihnsa.net4_crossing
alias translated4_real := CatalysisHopfERK.FeliuKaihnsa.translated4_real
alias net4Deleted_flux := CatalysisHopfERK.FeliuKaihnsa.net4Deleted_flux
alias net4Deleted_jac := CatalysisHopfERK.FeliuKaihnsa.net4Deleted_jac
alias net4Deleted_charpoly := CatalysisHopfERK.FeliuKaihnsa.net4Deleted_charpoly
alias net4Deleted_distinct := CatalysisHopfERK.FeliuKaihnsa.net4Deleted_distinct
alias net4Deleted_no_crossing := CatalysisHopfERK.FeliuKaihnsa.net4Deleted_no_crossing
alias net4Deleted_reduced := CatalysisHopfERK.FeliuKaihnsa.net4Deleted_reduced
alias net4Deleted_no_pair := CatalysisHopfERK.FeliuKaihnsa.net4Deleted_no_pair
alias net4Deleted_reduced_distinct := CatalysisHopfERK.FeliuKaihnsa.net4Deleted_reduced_distinct

/-! ## Bimolecular reverse implication -/

alias netLV_motif := CatalysisHopfERK.FeliuKaihnsa.netLV_motif
alias netLV_channels := CatalysisHopfERK.FeliuKaihnsa.netLV_channels
alias netLV_stoich := CatalysisHopfERK.FeliuKaihnsa.netLV_stoich
alias lvUnit_positive := CatalysisHopfERK.FeliuKaihnsa.lvUnit_positive
alias lvUnit_equilibrium := CatalysisHopfERK.FeliuKaihnsa.lvUnit_equilibrium
alias lvUnit_pair := CatalysisHopfERK.FeliuKaihnsa.lvUnit_pair
alias netLV_positive := CatalysisHopfERK.FeliuKaihnsa.netLV_positive
alias netLV_equilibrium := CatalysisHopfERK.FeliuKaihnsa.netLV_equilibrium
alias netLV_charpoly := CatalysisHopfERK.FeliuKaihnsa.netLV_charpoly
alias netLV_jacobian := CatalysisHopfERK.FeliuKaihnsa.netLV_jacobian
alias netLVFull_flux := CatalysisHopfERK.FeliuKaihnsa.netLVFull_flux
alias netLVFull_jac := CatalysisHopfERK.FeliuKaihnsa.netLVFull_jac
alias netLVFull_no_crossing := CatalysisHopfERK.FeliuKaihnsa.netLVFull_no_crossing
alias netLVFull_charpoly := CatalysisHopfERK.FeliuKaihnsa.netLVFull_charpoly
alias netLVFull_no_pair := CatalysisHopfERK.FeliuKaihnsa.netLVFull_no_pair
alias netLVDeleted_flux := CatalysisHopfERK.FeliuKaihnsa.netLVDeleted_flux
alias netLVDeleted_jac := CatalysisHopfERK.FeliuKaihnsa.netLVDeleted_jac
alias netLVDeleted_charpoly := CatalysisHopfERK.FeliuKaihnsa.netLVDeleted_charpoly
alias netLVDeleted_distinct := CatalysisHopfERK.FeliuKaihnsa.netLVDeleted_distinct

/-! ## Two-species boundary -/

alias planar_discriminants := CatalysisHopfERK.FeliuKaihnsa.planar_discriminants

end CatalysisHopfERK.FeliuKaihnsa.Statement
