import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk0
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk1
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk2
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk3
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk4
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk5
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk6
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk7
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk8
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk9
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk10
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk11
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk12
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk13
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk14
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk15
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk16
import Conjectures.PerdewSunFx.Sub120.Sub120SampleChunk17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
open PerdewSunReflect
theorem sampleJoin {k : Nat} {v : IV} {l r : Map IV} (a : siCheck k v = true) (b : samplesOK l = true) (c : samplesOK r = true) : samplesOK (.node k v l r) = true := by simp only [samplesOK,a,b,c,Bool.and_self]
theorem samplesLLLLLLL_ok : samplesOK samplesLLLLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLLLLL_ok samplesLLLLLLLR_ok
theorem samplesLLLLLLR_ok : samplesOK samplesLLLLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLLLRL_ok samplesLLLLLLRR_ok
theorem samplesLLLLLL_ok : samplesOK samplesLLLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLLLL_ok samplesLLLLLLR_ok
theorem samplesLLLLLRL_ok : samplesOK samplesLLLLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLLRLL_ok samplesLLLLLRLR_ok
theorem samplesLLLLLRR_ok : samplesOK samplesLLLLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLLRRL_ok samplesLLLLLRRR_ok
theorem samplesLLLLLR_ok : samplesOK samplesLLLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLLRL_ok samplesLLLLLRR_ok
theorem samplesLLLLL_ok : samplesOK samplesLLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLLL_ok samplesLLLLLR_ok
theorem samplesLLLLRLL_ok : samplesOK samplesLLLLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLRLLL_ok samplesLLLLRLLR_ok
theorem samplesLLLLRLR_ok : samplesOK samplesLLLLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLRLRL_ok samplesLLLLRLRR_ok
theorem samplesLLLLRL_ok : samplesOK samplesLLLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLRLL_ok samplesLLLLRLR_ok
theorem samplesLLLLRRL_ok : samplesOK samplesLLLLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLRRLL_ok samplesLLLLRRLR_ok
theorem samplesLLLLRRR_ok : samplesOK samplesLLLLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLRRRL_ok samplesLLLLRRRR_ok
theorem samplesLLLLRR_ok : samplesOK samplesLLLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLRRL_ok samplesLLLLRRR_ok
theorem samplesLLLLR_ok : samplesOK samplesLLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLRL_ok samplesLLLLRR_ok
theorem samplesLLLL_ok : samplesOK samplesLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLLL_ok samplesLLLLR_ok
theorem samplesLLLRLLL_ok : samplesOK samplesLLLRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRLLLL_ok samplesLLLRLLLR_ok
theorem samplesLLLRLLR_ok : samplesOK samplesLLLRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRLLRL_ok samplesLLLRLLRR_ok
theorem samplesLLLRLL_ok : samplesOK samplesLLLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRLLL_ok samplesLLLRLLR_ok
theorem samplesLLLRLRL_ok : samplesOK samplesLLLRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRLRLL_ok samplesLLLRLRLR_ok
theorem samplesLLLRLRR_ok : samplesOK samplesLLLRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRLRRL_ok samplesLLLRLRRR_ok
theorem samplesLLLRLR_ok : samplesOK samplesLLLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRLRL_ok samplesLLLRLRR_ok
theorem samplesLLLRL_ok : samplesOK samplesLLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRLL_ok samplesLLLRLR_ok
theorem samplesLLLRRLL_ok : samplesOK samplesLLLRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRRLLL_ok samplesLLLRRLLR_ok
theorem samplesLLLRRLR_ok : samplesOK samplesLLLRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRRLRL_ok samplesLLLRRLRR_ok
theorem samplesLLLRRL_ok : samplesOK samplesLLLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRRLL_ok samplesLLLRRLR_ok
theorem samplesLLLRRRL_ok : samplesOK samplesLLLRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRRRLL_ok samplesLLLRRRLR_ok
theorem samplesLLLRRRR_ok : samplesOK samplesLLLRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRRRRL_ok samplesLLLRRRRR_ok
theorem samplesLLLRRR_ok : samplesOK samplesLLLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRRRL_ok samplesLLLRRRR_ok
theorem samplesLLLRR_ok : samplesOK samplesLLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRRL_ok samplesLLLRRR_ok
theorem samplesLLLR_ok : samplesOK samplesLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLLRL_ok samplesLLLRR_ok
theorem samplesLLL_ok : samplesOK samplesLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLLL_ok samplesLLLR_ok
theorem samplesLLRLLLL_ok : samplesOK samplesLLRLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLLLLL_ok samplesLLRLLLLR_ok
theorem samplesLLRLLLR_ok : samplesOK samplesLLRLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLLLRL_ok samplesLLRLLLRR_ok
theorem samplesLLRLLL_ok : samplesOK samplesLLRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLLLL_ok samplesLLRLLLR_ok
theorem samplesLLRLLRL_ok : samplesOK samplesLLRLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLLRLL_ok samplesLLRLLRLR_ok
theorem samplesLLRLLRR_ok : samplesOK samplesLLRLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLLRRL_ok samplesLLRLLRRR_ok
theorem samplesLLRLLR_ok : samplesOK samplesLLRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLLRL_ok samplesLLRLLRR_ok
theorem samplesLLRLL_ok : samplesOK samplesLLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLLL_ok samplesLLRLLR_ok
theorem samplesLLRLRLL_ok : samplesOK samplesLLRLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLRLLL_ok samplesLLRLRLLR_ok
theorem samplesLLRLRLR_ok : samplesOK samplesLLRLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLRLRL_ok samplesLLRLRLRR_ok
theorem samplesLLRLRL_ok : samplesOK samplesLLRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLRLL_ok samplesLLRLRLR_ok
theorem samplesLLRLRRL_ok : samplesOK samplesLLRLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLRRLL_ok samplesLLRLRRLR_ok
theorem samplesLLRLRRR_ok : samplesOK samplesLLRLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLRRRL_ok samplesLLRLRRRR_ok
theorem samplesLLRLRR_ok : samplesOK samplesLLRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLRRL_ok samplesLLRLRRR_ok
theorem samplesLLRLR_ok : samplesOK samplesLLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLRL_ok samplesLLRLRR_ok
theorem samplesLLRL_ok : samplesOK samplesLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRLL_ok samplesLLRLR_ok
theorem samplesLLRRLLL_ok : samplesOK samplesLLRRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRLLLL_ok samplesLLRRLLLR_ok
theorem samplesLLRRLLR_ok : samplesOK samplesLLRRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRLLRL_ok samplesLLRRLLRR_ok
theorem samplesLLRRLL_ok : samplesOK samplesLLRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRLLL_ok samplesLLRRLLR_ok
theorem samplesLLRRLRL_ok : samplesOK samplesLLRRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRLRLL_ok samplesLLRRLRLR_ok
theorem samplesLLRRLRR_ok : samplesOK samplesLLRRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRLRRL_ok samplesLLRRLRRR_ok
theorem samplesLLRRLR_ok : samplesOK samplesLLRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRLRL_ok samplesLLRRLRR_ok
theorem samplesLLRRL_ok : samplesOK samplesLLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRLL_ok samplesLLRRLR_ok
theorem samplesLLRRRLL_ok : samplesOK samplesLLRRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRRLLL_ok samplesLLRRRLLR_ok
theorem samplesLLRRRLR_ok : samplesOK samplesLLRRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRRLRL_ok samplesLLRRRLRR_ok
theorem samplesLLRRRL_ok : samplesOK samplesLLRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRRLL_ok samplesLLRRRLR_ok
theorem samplesLLRRRRL_ok : samplesOK samplesLLRRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRRRLL_ok samplesLLRRRRLR_ok
theorem samplesLLRRRRR_ok : samplesOK samplesLLRRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRRRRL_ok samplesLLRRRRRR_ok
theorem samplesLLRRRR_ok : samplesOK samplesLLRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRRRL_ok samplesLLRRRRR_ok
theorem samplesLLRRR_ok : samplesOK samplesLLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRRL_ok samplesLLRRRR_ok
theorem samplesLLRR_ok : samplesOK samplesLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRRL_ok samplesLLRRR_ok
theorem samplesLLR_ok : samplesOK samplesLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLLRL_ok samplesLLRR_ok
theorem samplesLL_ok : samplesOK samplesLL = true := by
  exact sampleJoin (by decide +kernel) samplesLLL_ok samplesLLR_ok
theorem samplesLRLLLLL_ok : samplesOK samplesLRLLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLLLLL_ok samplesLRLLLLLR_ok
theorem samplesLRLLLLR_ok : samplesOK samplesLRLLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLLLRL_ok samplesLRLLLLRR_ok
theorem samplesLRLLLL_ok : samplesOK samplesLRLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLLLL_ok samplesLRLLLLR_ok
theorem samplesLRLLLRL_ok : samplesOK samplesLRLLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLLRLL_ok samplesLRLLLRLR_ok
theorem samplesLRLLLRR_ok : samplesOK samplesLRLLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLLRRL_ok samplesLRLLLRRR_ok
theorem samplesLRLLLR_ok : samplesOK samplesLRLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLLRL_ok samplesLRLLLRR_ok
theorem samplesLRLLL_ok : samplesOK samplesLRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLLL_ok samplesLRLLLR_ok
theorem samplesLRLLRLL_ok : samplesOK samplesLRLLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLRLLL_ok samplesLRLLRLLR_ok
theorem samplesLRLLRLR_ok : samplesOK samplesLRLLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLRLRL_ok samplesLRLLRLRR_ok
theorem samplesLRLLRL_ok : samplesOK samplesLRLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLRLL_ok samplesLRLLRLR_ok
theorem samplesLRLLRRL_ok : samplesOK samplesLRLLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLRRLL_ok samplesLRLLRRLR_ok
theorem samplesLRLLRRR_ok : samplesOK samplesLRLLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLRRRL_ok samplesLRLLRRRR_ok
theorem samplesLRLLRR_ok : samplesOK samplesLRLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLRRL_ok samplesLRLLRRR_ok
theorem samplesLRLLR_ok : samplesOK samplesLRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLRL_ok samplesLRLLRR_ok
theorem samplesLRLL_ok : samplesOK samplesLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLLL_ok samplesLRLLR_ok
theorem samplesLRLRLLL_ok : samplesOK samplesLRLRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRLLLL_ok samplesLRLRLLLR_ok
theorem samplesLRLRLLR_ok : samplesOK samplesLRLRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRLLRL_ok samplesLRLRLLRR_ok
theorem samplesLRLRLL_ok : samplesOK samplesLRLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRLLL_ok samplesLRLRLLR_ok
theorem samplesLRLRLRL_ok : samplesOK samplesLRLRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRLRLL_ok samplesLRLRLRLR_ok
theorem samplesLRLRLRR_ok : samplesOK samplesLRLRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRLRRL_ok samplesLRLRLRRR_ok
theorem samplesLRLRLR_ok : samplesOK samplesLRLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRLRL_ok samplesLRLRLRR_ok
theorem samplesLRLRL_ok : samplesOK samplesLRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRLL_ok samplesLRLRLR_ok
theorem samplesLRLRRLL_ok : samplesOK samplesLRLRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRRLLL_ok samplesLRLRRLLR_ok
theorem samplesLRLRRLR_ok : samplesOK samplesLRLRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRRLRL_ok samplesLRLRRLRR_ok
theorem samplesLRLRRL_ok : samplesOK samplesLRLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRRLL_ok samplesLRLRRLR_ok
theorem samplesLRLRRRL_ok : samplesOK samplesLRLRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRRRLL_ok samplesLRLRRRLR_ok
theorem samplesLRLRRRR_ok : samplesOK samplesLRLRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRRRRL_ok samplesLRLRRRRR_ok
theorem samplesLRLRRR_ok : samplesOK samplesLRLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRRRL_ok samplesLRLRRRR_ok
theorem samplesLRLRR_ok : samplesOK samplesLRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRRL_ok samplesLRLRRR_ok
theorem samplesLRLR_ok : samplesOK samplesLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRLRL_ok samplesLRLRR_ok
theorem samplesLRL_ok : samplesOK samplesLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRLL_ok samplesLRLR_ok
theorem samplesLRRLLLL_ok : samplesOK samplesLRRLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLLLLL_ok samplesLRRLLLLR_ok
theorem samplesLRRLLLR_ok : samplesOK samplesLRRLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLLLRL_ok samplesLRRLLLRR_ok
theorem samplesLRRLLL_ok : samplesOK samplesLRRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLLLL_ok samplesLRRLLLR_ok
theorem samplesLRRLLRL_ok : samplesOK samplesLRRLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLLRLL_ok samplesLRRLLRLR_ok
theorem samplesLRRLLRR_ok : samplesOK samplesLRRLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLLRRL_ok samplesLRRLLRRR_ok
theorem samplesLRRLLR_ok : samplesOK samplesLRRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLLRL_ok samplesLRRLLRR_ok
theorem samplesLRRLL_ok : samplesOK samplesLRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLLL_ok samplesLRRLLR_ok
theorem samplesLRRLRLL_ok : samplesOK samplesLRRLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLRLLL_ok samplesLRRLRLLR_ok
theorem samplesLRRLRLR_ok : samplesOK samplesLRRLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLRLRL_ok samplesLRRLRLRR_ok
theorem samplesLRRLRL_ok : samplesOK samplesLRRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLRLL_ok samplesLRRLRLR_ok
theorem samplesLRRLRRL_ok : samplesOK samplesLRRLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLRRLL_ok samplesLRRLRRLR_ok
theorem samplesLRRLRRR_ok : samplesOK samplesLRRLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLRRRL_ok samplesLRRLRRRR_ok
theorem samplesLRRLRR_ok : samplesOK samplesLRRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLRRL_ok samplesLRRLRRR_ok
theorem samplesLRRLR_ok : samplesOK samplesLRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLRL_ok samplesLRRLRR_ok
theorem samplesLRRL_ok : samplesOK samplesLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRLL_ok samplesLRRLR_ok
theorem samplesLRRRLLL_ok : samplesOK samplesLRRRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRLLLL_ok samplesLRRRLLLR_ok
theorem samplesLRRRLLR_ok : samplesOK samplesLRRRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRLLRL_ok samplesLRRRLLRR_ok
theorem samplesLRRRLL_ok : samplesOK samplesLRRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRLLL_ok samplesLRRRLLR_ok
theorem samplesLRRRLRL_ok : samplesOK samplesLRRRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRLRLL_ok samplesLRRRLRLR_ok
theorem samplesLRRRLRR_ok : samplesOK samplesLRRRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRLRRL_ok samplesLRRRLRRR_ok
theorem samplesLRRRLR_ok : samplesOK samplesLRRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRLRL_ok samplesLRRRLRR_ok
theorem samplesLRRRL_ok : samplesOK samplesLRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRLL_ok samplesLRRRLR_ok
theorem samplesLRRRRLL_ok : samplesOK samplesLRRRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRRLLL_ok samplesLRRRRLLR_ok
theorem samplesLRRRRLR_ok : samplesOK samplesLRRRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRRLRL_ok samplesLRRRRLRR_ok
theorem samplesLRRRRL_ok : samplesOK samplesLRRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRRLL_ok samplesLRRRRLR_ok
theorem samplesLRRRRRL_ok : samplesOK samplesLRRRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRRRLL_ok samplesLRRRRRLR_ok
theorem samplesLRRRRRR_ok : samplesOK samplesLRRRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRRRRL_ok samplesLRRRRRRR_ok
theorem samplesLRRRRR_ok : samplesOK samplesLRRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRRRL_ok samplesLRRRRRR_ok
theorem samplesLRRRR_ok : samplesOK samplesLRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRRL_ok samplesLRRRRR_ok
theorem samplesLRRR_ok : samplesOK samplesLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRRL_ok samplesLRRRR_ok
theorem samplesLRR_ok : samplesOK samplesLRR = true := by
  exact sampleJoin (by decide +kernel) samplesLRRL_ok samplesLRRR_ok
theorem samplesLR_ok : samplesOK samplesLR = true := by
  exact sampleJoin (by decide +kernel) samplesLRL_ok samplesLRR_ok
theorem samplesL_ok : samplesOK samplesL = true := by
  exact sampleJoin (by decide +kernel) samplesLL_ok samplesLR_ok
theorem samplesRLLLLLL_ok : samplesOK samplesRLLLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLLLLL_ok samplesRLLLLLLR_ok
theorem samplesRLLLLLR_ok : samplesOK samplesRLLLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLLLRL_ok samplesRLLLLLRR_ok
theorem samplesRLLLLL_ok : samplesOK samplesRLLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLLLL_ok samplesRLLLLLR_ok
theorem samplesRLLLLRL_ok : samplesOK samplesRLLLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLLRLL_ok samplesRLLLLRLR_ok
theorem samplesRLLLLRR_ok : samplesOK samplesRLLLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLLRRL_ok samplesRLLLLRRR_ok
theorem samplesRLLLLR_ok : samplesOK samplesRLLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLLRL_ok samplesRLLLLRR_ok
theorem samplesRLLLL_ok : samplesOK samplesRLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLLL_ok samplesRLLLLR_ok
theorem samplesRLLLRLL_ok : samplesOK samplesRLLLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLRLLL_ok samplesRLLLRLLR_ok
theorem samplesRLLLRLR_ok : samplesOK samplesRLLLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLRLRL_ok samplesRLLLRLRR_ok
theorem samplesRLLLRL_ok : samplesOK samplesRLLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLRLL_ok samplesRLLLRLR_ok
theorem samplesRLLLRRL_ok : samplesOK samplesRLLLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLRRLL_ok samplesRLLLRRLR_ok
theorem samplesRLLLRRR_ok : samplesOK samplesRLLLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLRRRL_ok samplesRLLLRRRR_ok
theorem samplesRLLLRR_ok : samplesOK samplesRLLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLRRL_ok samplesRLLLRRR_ok
theorem samplesRLLLR_ok : samplesOK samplesRLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLRL_ok samplesRLLLRR_ok
theorem samplesRLLL_ok : samplesOK samplesRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLLL_ok samplesRLLLR_ok
theorem samplesRLLRLLL_ok : samplesOK samplesRLLRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRLLLL_ok samplesRLLRLLLR_ok
theorem samplesRLLRLLR_ok : samplesOK samplesRLLRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRLLRL_ok samplesRLLRLLRR_ok
theorem samplesRLLRLL_ok : samplesOK samplesRLLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRLLL_ok samplesRLLRLLR_ok
theorem samplesRLLRLRL_ok : samplesOK samplesRLLRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRLRLL_ok samplesRLLRLRLR_ok
theorem samplesRLLRLRR_ok : samplesOK samplesRLLRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRLRRL_ok samplesRLLRLRRR_ok
theorem samplesRLLRLR_ok : samplesOK samplesRLLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRLRL_ok samplesRLLRLRR_ok
theorem samplesRLLRL_ok : samplesOK samplesRLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRLL_ok samplesRLLRLR_ok
theorem samplesRLLRRLL_ok : samplesOK samplesRLLRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRRLLL_ok samplesRLLRRLLR_ok
theorem samplesRLLRRLR_ok : samplesOK samplesRLLRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRRLRL_ok samplesRLLRRLRR_ok
theorem samplesRLLRRL_ok : samplesOK samplesRLLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRRLL_ok samplesRLLRRLR_ok
theorem samplesRLLRRRL_ok : samplesOK samplesRLLRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRRRLL_ok samplesRLLRRRLR_ok
theorem samplesRLLRRRR_ok : samplesOK samplesRLLRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRRRRL_ok samplesRLLRRRRR_ok
theorem samplesRLLRRR_ok : samplesOK samplesRLLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRRRL_ok samplesRLLRRRR_ok
theorem samplesRLLRR_ok : samplesOK samplesRLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRRL_ok samplesRLLRRR_ok
theorem samplesRLLR_ok : samplesOK samplesRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLLRL_ok samplesRLLRR_ok
theorem samplesRLL_ok : samplesOK samplesRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLLL_ok samplesRLLR_ok
theorem samplesRLRLLLL_ok : samplesOK samplesRLRLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLLLLL_ok samplesRLRLLLLR_ok
theorem samplesRLRLLLR_ok : samplesOK samplesRLRLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLLLRL_ok samplesRLRLLLRR_ok
theorem samplesRLRLLL_ok : samplesOK samplesRLRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLLLL_ok samplesRLRLLLR_ok
theorem samplesRLRLLRL_ok : samplesOK samplesRLRLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLLRLL_ok samplesRLRLLRLR_ok
theorem samplesRLRLLRR_ok : samplesOK samplesRLRLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLLRRL_ok samplesRLRLLRRR_ok
theorem samplesRLRLLR_ok : samplesOK samplesRLRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLLRL_ok samplesRLRLLRR_ok
theorem samplesRLRLL_ok : samplesOK samplesRLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLLL_ok samplesRLRLLR_ok
theorem samplesRLRLRLL_ok : samplesOK samplesRLRLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLRLLL_ok samplesRLRLRLLR_ok
theorem samplesRLRLRLR_ok : samplesOK samplesRLRLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLRLRL_ok samplesRLRLRLRR_ok
theorem samplesRLRLRL_ok : samplesOK samplesRLRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLRLL_ok samplesRLRLRLR_ok
theorem samplesRLRLRRL_ok : samplesOK samplesRLRLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLRRLL_ok samplesRLRLRRLR_ok
theorem samplesRLRLRRR_ok : samplesOK samplesRLRLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLRRRL_ok samplesRLRLRRRR_ok
theorem samplesRLRLRR_ok : samplesOK samplesRLRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLRRL_ok samplesRLRLRRR_ok
theorem samplesRLRLR_ok : samplesOK samplesRLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLRL_ok samplesRLRLRR_ok
theorem samplesRLRL_ok : samplesOK samplesRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRLL_ok samplesRLRLR_ok
theorem samplesRLRRLLL_ok : samplesOK samplesRLRRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRLLLL_ok samplesRLRRLLLR_ok
theorem samplesRLRRLLR_ok : samplesOK samplesRLRRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRLLRL_ok samplesRLRRLLRR_ok
theorem samplesRLRRLL_ok : samplesOK samplesRLRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRLLL_ok samplesRLRRLLR_ok
theorem samplesRLRRLRL_ok : samplesOK samplesRLRRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRLRLL_ok samplesRLRRLRLR_ok
theorem samplesRLRRLRR_ok : samplesOK samplesRLRRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRLRRL_ok samplesRLRRLRRR_ok
theorem samplesRLRRLR_ok : samplesOK samplesRLRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRLRL_ok samplesRLRRLRR_ok
theorem samplesRLRRL_ok : samplesOK samplesRLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRLL_ok samplesRLRRLR_ok
theorem samplesRLRRRLL_ok : samplesOK samplesRLRRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRRLLL_ok samplesRLRRRLLR_ok
theorem samplesRLRRRLR_ok : samplesOK samplesRLRRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRRLRL_ok samplesRLRRRLRR_ok
theorem samplesRLRRRL_ok : samplesOK samplesRLRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRRLL_ok samplesRLRRRLR_ok
theorem samplesRLRRRRL_ok : samplesOK samplesRLRRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRRRLL_ok samplesRLRRRRLR_ok
theorem samplesRLRRRRR_ok : samplesOK samplesRLRRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRRRRL_ok samplesRLRRRRRR_ok
theorem samplesRLRRRR_ok : samplesOK samplesRLRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRRRL_ok samplesRLRRRRR_ok
theorem samplesRLRRR_ok : samplesOK samplesRLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRRL_ok samplesRLRRRR_ok
theorem samplesRLRR_ok : samplesOK samplesRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRRL_ok samplesRLRRR_ok
theorem samplesRLR_ok : samplesOK samplesRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRLRL_ok samplesRLRR_ok
theorem samplesRL_ok : samplesOK samplesRL = true := by
  exact sampleJoin (by decide +kernel) samplesRLL_ok samplesRLR_ok
theorem samplesRRLLLLL_ok : samplesOK samplesRRLLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLLLLL_ok samplesRRLLLLLR_ok
theorem samplesRRLLLLR_ok : samplesOK samplesRRLLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLLLRL_ok samplesRRLLLLRR_ok
theorem samplesRRLLLL_ok : samplesOK samplesRRLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLLLL_ok samplesRRLLLLR_ok
theorem samplesRRLLLRL_ok : samplesOK samplesRRLLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLLRLL_ok samplesRRLLLRLR_ok
theorem samplesRRLLLRR_ok : samplesOK samplesRRLLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLLRRL_ok samplesRRLLLRRR_ok
theorem samplesRRLLLR_ok : samplesOK samplesRRLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLLRL_ok samplesRRLLLRR_ok
theorem samplesRRLLL_ok : samplesOK samplesRRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLLL_ok samplesRRLLLR_ok
theorem samplesRRLLRLL_ok : samplesOK samplesRRLLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLRLLL_ok samplesRRLLRLLR_ok
theorem samplesRRLLRLR_ok : samplesOK samplesRRLLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLRLRL_ok samplesRRLLRLRR_ok
theorem samplesRRLLRL_ok : samplesOK samplesRRLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLRLL_ok samplesRRLLRLR_ok
theorem samplesRRLLRRL_ok : samplesOK samplesRRLLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLRRLL_ok samplesRRLLRRLR_ok
theorem samplesRRLLRRR_ok : samplesOK samplesRRLLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLRRRL_ok samplesRRLLRRRR_ok
theorem samplesRRLLRR_ok : samplesOK samplesRRLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLRRL_ok samplesRRLLRRR_ok
theorem samplesRRLLR_ok : samplesOK samplesRRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLRL_ok samplesRRLLRR_ok
theorem samplesRRLL_ok : samplesOK samplesRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLLL_ok samplesRRLLR_ok
theorem samplesRRLRLLL_ok : samplesOK samplesRRLRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRLLLL_ok samplesRRLRLLLR_ok
theorem samplesRRLRLLR_ok : samplesOK samplesRRLRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRLLRL_ok samplesRRLRLLRR_ok
theorem samplesRRLRLL_ok : samplesOK samplesRRLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRLLL_ok samplesRRLRLLR_ok
theorem samplesRRLRLRL_ok : samplesOK samplesRRLRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRLRLL_ok samplesRRLRLRLR_ok
theorem samplesRRLRLRR_ok : samplesOK samplesRRLRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRLRRL_ok samplesRRLRLRRR_ok
theorem samplesRRLRLR_ok : samplesOK samplesRRLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRLRL_ok samplesRRLRLRR_ok
theorem samplesRRLRL_ok : samplesOK samplesRRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRLL_ok samplesRRLRLR_ok
theorem samplesRRLRRLL_ok : samplesOK samplesRRLRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRRLLL_ok samplesRRLRRLLR_ok
theorem samplesRRLRRLR_ok : samplesOK samplesRRLRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRRLRL_ok samplesRRLRRLRR_ok
theorem samplesRRLRRL_ok : samplesOK samplesRRLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRRLL_ok samplesRRLRRLR_ok
theorem samplesRRLRRRL_ok : samplesOK samplesRRLRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRRRLL_ok samplesRRLRRRLR_ok
theorem samplesRRLRRRR_ok : samplesOK samplesRRLRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRRRRL_ok samplesRRLRRRRR_ok
theorem samplesRRLRRR_ok : samplesOK samplesRRLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRRRL_ok samplesRRLRRRR_ok
theorem samplesRRLRR_ok : samplesOK samplesRRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRRL_ok samplesRRLRRR_ok
theorem samplesRRLR_ok : samplesOK samplesRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRLRL_ok samplesRRLRR_ok
theorem samplesRRL_ok : samplesOK samplesRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRLL_ok samplesRRLR_ok
theorem samplesRRRLLLL_ok : samplesOK samplesRRRLLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLLLLL_ok samplesRRRLLLLR_ok
theorem samplesRRRLLLR_ok : samplesOK samplesRRRLLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLLLRL_ok samplesRRRLLLRR_ok
theorem samplesRRRLLL_ok : samplesOK samplesRRRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLLLL_ok samplesRRRLLLR_ok
theorem samplesRRRLLRL_ok : samplesOK samplesRRRLLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLLRLL_ok samplesRRRLLRLR_ok
theorem samplesRRRLLRR_ok : samplesOK samplesRRRLLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLLRRL_ok samplesRRRLLRRR_ok
theorem samplesRRRLLR_ok : samplesOK samplesRRRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLLRL_ok samplesRRRLLRR_ok
theorem samplesRRRLL_ok : samplesOK samplesRRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLLL_ok samplesRRRLLR_ok
theorem samplesRRRLRLL_ok : samplesOK samplesRRRLRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLRLLL_ok samplesRRRLRLLR_ok
theorem samplesRRRLRLR_ok : samplesOK samplesRRRLRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLRLRL_ok samplesRRRLRLRR_ok
theorem samplesRRRLRL_ok : samplesOK samplesRRRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLRLL_ok samplesRRRLRLR_ok
theorem samplesRRRLRRL_ok : samplesOK samplesRRRLRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLRRLL_ok samplesRRRLRRLR_ok
theorem samplesRRRLRRR_ok : samplesOK samplesRRRLRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLRRRL_ok samplesRRRLRRRR_ok
theorem samplesRRRLRR_ok : samplesOK samplesRRRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLRRL_ok samplesRRRLRRR_ok
theorem samplesRRRLR_ok : samplesOK samplesRRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLRL_ok samplesRRRLRR_ok
theorem samplesRRRL_ok : samplesOK samplesRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRLL_ok samplesRRRLR_ok
theorem samplesRRRRLLL_ok : samplesOK samplesRRRRLLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRLLLL_ok samplesRRRRLLLR_ok
theorem samplesRRRRLLR_ok : samplesOK samplesRRRRLLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRLLRL_ok samplesRRRRLLRR_ok
theorem samplesRRRRLL_ok : samplesOK samplesRRRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRLLL_ok samplesRRRRLLR_ok
theorem samplesRRRRLRL_ok : samplesOK samplesRRRRLRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRLRLL_ok samplesRRRRLRLR_ok
theorem samplesRRRRLRR_ok : samplesOK samplesRRRRLRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRLRRL_ok samplesRRRRLRRR_ok
theorem samplesRRRRLR_ok : samplesOK samplesRRRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRLRL_ok samplesRRRRLRR_ok
theorem samplesRRRRL_ok : samplesOK samplesRRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRLL_ok samplesRRRRLR_ok
theorem samplesRRRRRLL_ok : samplesOK samplesRRRRRLL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRRLLL_ok samplesRRRRRLLR_ok
theorem samplesRRRRRLR_ok : samplesOK samplesRRRRRLR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRRLRL_ok samplesRRRRRLRR_ok
theorem samplesRRRRRL_ok : samplesOK samplesRRRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRRLL_ok samplesRRRRRLR_ok
theorem samplesRRRRRRL_ok : samplesOK samplesRRRRRRL = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRRRLL_ok samplesRRRRRRLR_ok
theorem samplesRRRRRRR_ok : samplesOK samplesRRRRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRRRRL_ok samplesRRRRRRRR_ok
theorem samplesRRRRRR_ok : samplesOK samplesRRRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRRRL_ok samplesRRRRRRR_ok
theorem samplesRRRRR_ok : samplesOK samplesRRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRRL_ok samplesRRRRRR_ok
theorem samplesRRRR_ok : samplesOK samplesRRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRRL_ok samplesRRRRR_ok
theorem samplesRRR_ok : samplesOK samplesRRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRRL_ok samplesRRRR_ok
theorem samplesRR_ok : samplesOK samplesRR = true := by
  exact sampleJoin (by decide +kernel) samplesRRL_ok samplesRRR_ok
theorem samplesR_ok : samplesOK samplesR = true := by
  exact sampleJoin (by decide +kernel) samplesRL_ok samplesRR_ok
theorem samples_ok : samplesOK samples = true := by
  exact sampleJoin (by decide +kernel) samplesL_ok samplesR_ok
end PerdewSunFx.Sub120
