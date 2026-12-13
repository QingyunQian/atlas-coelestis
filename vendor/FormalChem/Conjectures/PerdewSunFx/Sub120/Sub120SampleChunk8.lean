import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLRLLL_ok : samplesOK samplesLLLLRLLL = true := by decide +kernel
theorem samplesLLLRRLRL_ok : samplesOK samplesLLLRRLRL = true := by decide +kernel
theorem samplesLLRLRRLL_ok : samplesOK samplesLLRLRRLL = true := by decide +kernel
theorem samplesLLRRRRRL_ok : samplesOK samplesLLRRRRRL = true := by decide +kernel
theorem samplesLRLRLLLL_ok : samplesOK samplesLRLRLLLL = true := by decide +kernel
theorem samplesLRRLLLRL_ok : samplesOK samplesLRRLLLRL = true := by decide +kernel
theorem samplesLRRRLRLL_ok : samplesOK samplesLRRRLRLL = true := by decide +kernel
theorem samplesRLLLLRRL_ok : samplesOK samplesRLLLLRRL = true := by decide +kernel
theorem samplesRLLRRLLL_ok : samplesOK samplesRLLRRLLL = true := by decide +kernel
theorem samplesRLRLRLRL_ok : samplesOK samplesRLRLRLRL = true := by decide +kernel
theorem samplesRLRRRRLL_ok : samplesOK samplesRLRRRRLL = true := by decide +kernel
theorem samplesRRLLRRRL_ok : samplesOK samplesRRLLRRRL = true := by decide +kernel
theorem samplesRRRLLLLL_ok : samplesOK samplesRRRLLLLL = true := by decide +kernel
theorem samplesRRRRLLRL_ok : samplesOK samplesRRRRLLRL = true := by decide +kernel
end PerdewSunFx.Sub120
