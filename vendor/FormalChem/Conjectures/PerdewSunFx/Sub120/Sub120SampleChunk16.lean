import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLRLLLL_ok : samplesOK samplesLLLRLLLL = true := by decide +kernel
theorem samplesLLRLLLRL_ok : samplesOK samplesLLRLLLRL = true := by decide +kernel
theorem samplesLLRRLRLL_ok : samplesOK samplesLLRRLRLL = true := by decide +kernel
theorem samplesLRLLLRRL_ok : samplesOK samplesLRLLLRRL = true := by decide +kernel
theorem samplesLRLRRLLL_ok : samplesOK samplesLRLRRLLL = true := by decide +kernel
theorem samplesLRRLRLRL_ok : samplesOK samplesLRRLRLRL = true := by decide +kernel
theorem samplesLRRRRRLL_ok : samplesOK samplesLRRRRRLL = true := by decide +kernel
theorem samplesRLLLRRRL_ok : samplesOK samplesRLLLRRRL = true := by decide +kernel
theorem samplesRLRLLLLL_ok : samplesOK samplesRLRLLLLL = true := by decide +kernel
theorem samplesRLRRLLRL_ok : samplesOK samplesRLRRLLRL = true := by decide +kernel
theorem samplesRRLLLRLL_ok : samplesOK samplesRRLLLRLL = true := by decide +kernel
theorem samplesRRLRLRRL_ok : samplesOK samplesRRLRLRRL = true := by decide +kernel
theorem samplesRRRLRLLL_ok : samplesOK samplesRRRLRLLL = true := by decide +kernel
theorem samplesRRRRRLRL_ok : samplesOK samplesRRRRRLRL = true := by decide +kernel
end PerdewSunFx.Sub120
