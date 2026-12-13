import CoelestisStatements.ParticlePhysics.GellMannNishijima
import Mathlib.Tactic.NormNum

/-!
# PP-02 · Known-answer tests

The valence assignments for the proton, charged kaon and Ω⁻ exercise nonzero charges, cancellation
of baryon number, and both signs of strangeness. The expected sums are checked directly against
the definitions.
-/

namespace Coelestis.ParticlePhysics

open LightConstituent

private def proton : List LightConstituent := [.quark .up, .quark .up, .quark .down]
private def kaonPlus : List LightConstituent := [.quark .up, .antiquark .strange]
private def omegaMinus : List LightConstituent := [.quark .strange, .quark .strange, .quark .strange]

example : total electricCharge proton = 1 ∧ total isospinThird proton = 1 / 2 ∧
    total baryonNumber proton = 1 ∧ total strangeness proton = 0 := by
  norm_num [proton, total, electricCharge, isospinThird, baryonNumber, strangeness, signed]

example : total electricCharge kaonPlus = 1 ∧ total isospinThird kaonPlus = 1 / 2 ∧
    total baryonNumber kaonPlus = 0 ∧ total strangeness kaonPlus = 1 := by
  norm_num [kaonPlus, total, electricCharge, isospinThird, baryonNumber, strangeness, signed]

example : total electricCharge omegaMinus = -1 ∧ total isospinThird omegaMinus = 0 ∧
    total baryonNumber omegaMinus = 1 ∧ total strangeness omegaMinus = -3 := by
  norm_num [omegaMinus, total, electricCharge, isospinThird, baryonNumber, strangeness, signed]

end Coelestis.ParticlePhysics
