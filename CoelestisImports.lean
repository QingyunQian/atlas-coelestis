import Physlib.ClassicalMechanics.HarmonicOscillator.Solution.AmplitudePhase
import Physlib.ClassicalMechanics.HarmonicOscillator.Solution.Energy
import Physlib.ClassicalMechanics.Lagrangian.CriticalPoint
import Physlib.ClassicalMechanics.HamiltonianMechanics.PoissonBracket
import Physlib.Cosmology.FLRW.DeSitter
import Physlib.Cosmology.FLRW.Distances
import Physlib.Cosmology.FLRW.Solutions
import Physlib.Electromagnetism.Dynamics.IsExtrema
import Physlib.Electromagnetism.Kinematics.Boosts
import Physlib.Electromagnetism.Kinematics.FieldStrength
import Physlib.Electromagnetism.Kinematics.GaugeTransformation
import Physlib.Electromagnetism.PointParticle.ThreeDimension
import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
import Physlib.Electromagnetism.Vacuum.IsPlaneWave
import Physlib.Particles.BeyondTheStandardModel.RHN.AnomalyCancellation.PlusU1.HyperCharge
import Physlib.Particles.FlavorPhysics.CKMMatrix.Invariants
import Physlib.Particles.FlavorPhysics.CKMMatrix.StandardParameterization.StandardParameters
import Physlib.Particles.StandardModel.HiggsBoson.Basic
import Physlib.Particles.StandardModel.HiggsBoson.Potential
import Physlib.QFT.PerturbationTheory.WickAlgebra.WicksTheorem
import Physlib.QuantumMechanics.Hydrogen.LaplaceRungeLenzVector
import Physlib.QuantumMechanics.Operators.Uncertainty
import Physlib.Relativity.Causality.CausallyFollows
import Physlib.Relativity.Fermions.Dirac.GammaMatrices
import Physlib.Relativity.LorentzGroup.Basic
import Physlib.Relativity.LorentzGroup.Boosts.Basic
import Physlib.Relativity.LorentzGroup.Boosts.Apply
import Physlib.Relativity.SL2C.Basic
import Physlib.Relativity.SL2C.Cover
import Physlib.Relativity.Special.TwinParadox.Basic
import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.ClosedForm.MasslessSpace
import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.RetardedSolution
import PhyslibAlpha.Electromagnetism.BoxChargeConservation
import PhyslibAlpha.ProbabilisticTheory.CStarAlgebra.Stinespring.Dilation
import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.OrthonormalMeasurement
import PhyslibAlpha.ProbabilisticTheory.JordanOrderUnit.Lueders
import PhyslibAlpha.QuantumMechanics.AngularMomentum.ProjectionTheorem
import PhyslibAlpha.QuantumMechanics.AngularMomentum.SelectionRules
import PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinOrbit
import PhyslibAlpha.QuantumMechanics.Hydrogen.BoundStatesL2
import PhyslibAlpha.QuantumMechanics.Hydrogen.Eigenfunctions
import PhyslibAlpha.QuantumMechanics.Hydrogen.PauliSpectrum
import PhyslibAlpha.QuantumMechanics.Hydrogen.RadialCompleteness
import PhyslibAlpha.Relativity.Fermions.Dirac.MinimalDimension
import PhyslibAlpha.Relativity.General.Schwarzschild.IncompressibleSphere
import QuantumInfo.Channels.Unbundled
import QuantumInfo.Entropy.Relative
import QuantumInfo.Entropy.SSA
import QuantumInfo.Entropy.VonNeumann
import QuantumInfo.Operators.Unitary

/-!
# Catalogue imports from libraries that are not default build targets

Physlib (`vendor/physlib`) is vendored whole but is not a default target, so `lake build` compiles only
the modules something imports. This file imports every Physlib, PhyslibAlpha and QuantumInfo module that a
catalogue entry names in `from`, so those modules are built and checked for `sorry` like the rest.
`scripts/check_catalog.py` fails when an entry names a module missing here. Nothing is declared in this file.
-/
