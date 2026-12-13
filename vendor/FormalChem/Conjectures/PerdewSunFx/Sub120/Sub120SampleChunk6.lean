import Conjectures.PerdewSunFx.Sub120.Sub120SampleData
import Conjectures.PerdewSunFx.Sub120.Sub120Samples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PerdewSunFx.Sub120
theorem samplesLLLLLRRL_ok : samplesOK samplesLLLLLRRL = true := by decide +kernel
theorem samplesLLLRRLLL_ok : samplesOK samplesLLLRRLLL = true := by decide +kernel
theorem samplesLLRLRLRL_ok : samplesOK samplesLLRLRLRL = true := by decide +kernel
theorem samplesLLRRRRLL_ok : samplesOK samplesLLRRRRLL = true := by decide +kernel
theorem samplesLRLLRRRL_ok : samplesOK samplesLRLLRRRL = true := by decide +kernel
theorem samplesLRRLLLLL_ok : samplesOK samplesLRRLLLLL = true := by decide +kernel
theorem samplesLRRRLLRL_ok : samplesOK samplesLRRRLLRL = true := by decide +kernel
theorem samplesRLLLLRLL_ok : samplesOK samplesRLLLLRLL = true := by decide +kernel
theorem samplesRLLRLRRL_ok : samplesOK samplesRLLRLRRL = true := by decide +kernel
theorem samplesRLRLRLLL_ok : samplesOK samplesRLRLRLLL = true := by decide +kernel
theorem samplesRLRRRLRL_ok : samplesOK samplesRLRRRLRL = true := by decide +kernel
theorem samplesRRLLRRLL_ok : samplesOK samplesRRLLRRLL = true := by decide +kernel
theorem samplesRRLRRRRL_ok : samplesOK samplesRRLRRRRL = true := by decide +kernel
theorem samplesRRRRLLLL_ok : samplesOK samplesRRRRLLLL = true := by decide +kernel
end PerdewSunFx.Sub120
