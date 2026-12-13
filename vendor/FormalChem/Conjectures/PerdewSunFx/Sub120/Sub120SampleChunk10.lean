import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLRLRL_ok : samplesOK samplesLLLLRLRL = true := by decide +kernel
theorem samplesLLLRRRLL_ok : samplesOK samplesLLLRRRLL = true := by decide +kernel
theorem samplesLLRLRRRL_ok : samplesOK samplesLLRLRRRL = true := by decide +kernel
theorem samplesLRLLLLLL_ok : samplesOK samplesLRLLLLLL = true := by decide +kernel
theorem samplesLRLRLLRL_ok : samplesOK samplesLRLRLLRL = true := by decide +kernel
theorem samplesLRRLLRLL_ok : samplesOK samplesLRRLLRLL = true := by decide +kernel
theorem samplesLRRRLRRL_ok : samplesOK samplesLRRRLRRL = true := by decide +kernel
theorem samplesRLLLRLLL_ok : samplesOK samplesRLLLRLLL = true := by decide +kernel
theorem samplesRLLRRLRL_ok : samplesOK samplesRLLRRLRL = true := by decide +kernel
theorem samplesRLRLRRLL_ok : samplesOK samplesRLRLRRLL = true := by decide +kernel
theorem samplesRLRRRRRL_ok : samplesOK samplesRLRRRRRL = true := by decide +kernel
theorem samplesRRLRLLLL_ok : samplesOK samplesRRLRLLLL = true := by decide +kernel
theorem samplesRRRLLLRL_ok : samplesOK samplesRRRLLLRL = true := by decide +kernel
theorem samplesRRRRLRLL_ok : samplesOK samplesRRRRLRLL = true := by decide +kernel
end PerdewSunFx.Sub120
