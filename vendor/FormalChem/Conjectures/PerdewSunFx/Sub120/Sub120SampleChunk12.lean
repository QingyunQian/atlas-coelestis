import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLRRLL_ok : samplesOK samplesLLLLRRLL = true := by decide +kernel
theorem samplesLLLRRRRL_ok : samplesOK samplesLLLRRRRL = true := by decide +kernel
theorem samplesLLRRLLLL_ok : samplesOK samplesLLRRLLLL = true := by decide +kernel
theorem samplesLRLLLLRL_ok : samplesOK samplesLRLLLLRL = true := by decide +kernel
theorem samplesLRLRLRLL_ok : samplesOK samplesLRLRLRLL = true := by decide +kernel
theorem samplesLRRLLRRL_ok : samplesOK samplesLRRLLRRL = true := by decide +kernel
theorem samplesLRRRRLLL_ok : samplesOK samplesLRRRRLLL = true := by decide +kernel
theorem samplesRLLLRLRL_ok : samplesOK samplesRLLLRLRL = true := by decide +kernel
theorem samplesRLLRRRLL_ok : samplesOK samplesRLLRRRLL = true := by decide +kernel
theorem samplesRLRLRRRL_ok : samplesOK samplesRLRLRRRL = true := by decide +kernel
theorem samplesRRLLLLLL_ok : samplesOK samplesRRLLLLLL = true := by decide +kernel
theorem samplesRRLRLLRL_ok : samplesOK samplesRRLRLLRL = true := by decide +kernel
theorem samplesRRRLLRLL_ok : samplesOK samplesRRRLLRLL = true := by decide +kernel
theorem samplesRRRRLRRL_ok : samplesOK samplesRRRRLRRL = true := by decide +kernel
end PerdewSunFx.Sub120
