import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLRRRL_ok : samplesOK samplesLLLLRRRL = true := by decide +kernel
theorem samplesLLRLLLLL_ok : samplesOK samplesLLRLLLLL = true := by decide +kernel
theorem samplesLLRRLLRL_ok : samplesOK samplesLLRRLLRL = true := by decide +kernel
theorem samplesLRLLLRLL_ok : samplesOK samplesLRLLLRLL = true := by decide +kernel
theorem samplesLRLRLRRL_ok : samplesOK samplesLRLRLRRL = true := by decide +kernel
theorem samplesLRRLRLLL_ok : samplesOK samplesLRRLRLLL = true := by decide +kernel
theorem samplesLRRRRLRL_ok : samplesOK samplesLRRRRLRL = true := by decide +kernel
theorem samplesRLLLRRLL_ok : samplesOK samplesRLLLRRLL = true := by decide +kernel
theorem samplesRLLRRRRL_ok : samplesOK samplesRLLRRRRL = true := by decide +kernel
theorem samplesRLRRLLLL_ok : samplesOK samplesRLRRLLLL = true := by decide +kernel
theorem samplesRRLLLLRL_ok : samplesOK samplesRRLLLLRL = true := by decide +kernel
theorem samplesRRLRLRLL_ok : samplesOK samplesRRLRLRLL = true := by decide +kernel
theorem samplesRRRLLRRL_ok : samplesOK samplesRRRLLRRL = true := by decide +kernel
theorem samplesRRRRRLLL_ok : samplesOK samplesRRRRRLLL = true := by decide +kernel
end PerdewSunFx.Sub120
