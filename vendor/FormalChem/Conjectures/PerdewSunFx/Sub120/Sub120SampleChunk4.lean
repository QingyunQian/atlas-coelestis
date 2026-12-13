import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLLRLL_ok : samplesOK samplesLLLLLRLL = true := by decide +kernel
theorem samplesLLLRLRRL_ok : samplesOK samplesLLLRLRRL = true := by decide +kernel
theorem samplesLLRLRLLL_ok : samplesOK samplesLLRLRLLL = true := by decide +kernel
theorem samplesLLRRRLRL_ok : samplesOK samplesLLRRRLRL = true := by decide +kernel
theorem samplesLRLLRRLL_ok : samplesOK samplesLRLLRRLL = true := by decide +kernel
theorem samplesLRLRRRRL_ok : samplesOK samplesLRLRRRRL = true := by decide +kernel
theorem samplesLRRRLLLL_ok : samplesOK samplesLRRRLLLL = true := by decide +kernel
theorem samplesRLLLLLRL_ok : samplesOK samplesRLLLLLRL = true := by decide +kernel
theorem samplesRLLRLRLL_ok : samplesOK samplesRLLRLRLL = true := by decide +kernel
theorem samplesRLRLLRRL_ok : samplesOK samplesRLRLLRRL = true := by decide +kernel
theorem samplesRLRRRLLL_ok : samplesOK samplesRLRRRLLL = true := by decide +kernel
theorem samplesRRLLRLRL_ok : samplesOK samplesRRLLRLRL = true := by decide +kernel
theorem samplesRRLRRRLL_ok : samplesOK samplesRRLRRRLL = true := by decide +kernel
theorem samplesRRRLRRRL_ok : samplesOK samplesRRRLRRRL = true := by decide +kernel
end PerdewSunFx.Sub120
